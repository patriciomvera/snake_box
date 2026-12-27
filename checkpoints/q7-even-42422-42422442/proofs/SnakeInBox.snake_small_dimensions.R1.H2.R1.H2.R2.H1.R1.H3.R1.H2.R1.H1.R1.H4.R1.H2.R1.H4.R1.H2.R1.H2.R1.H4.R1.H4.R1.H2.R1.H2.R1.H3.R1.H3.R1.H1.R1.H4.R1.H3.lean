import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34702 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1024097) (lf 9002758787979561713686) (lf 155653)) (node (lf 1044936280432214152) (lf 1144009973803499566) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 9298077834343338311710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 1130531059885998102) (lf 15101305041) (lf 15101305041))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 9002947957855609290808) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 1080981565829988419) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 8265006131814288850990) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 1062963871671484496) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 3514795) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368533) (lf 1008916274136858696) (lf 14564368533) (lf 14564368533)) (node (lf 62129856946257) (lf 8560181037701221892104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12886196380) (lf 711654507528044572) (lf 12886196380) (lf 12886196380)) (node (lf 4094074909) (lf 131956428636256) (lf 4094074909) (lf 4094074909)) (node (lf 679963) (lf 698136016963354636) (lf 679963) (lf 679963)) (node (lf 1144050111280365782) (lf 6124994650483552600078) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 6789194542823244169252) (lf 2483101701)) (node (lf 59926672416805) (lf 900825489529700416) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 7527055302971760164908) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 936839992360697894) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3391803) (lf 8560262142076933308496) (lf 918828891447050372)) (node (lf 132504104607919) (lf 94568469331996) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 9371954891426951331886) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044239291965446) (lf 3252619) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 1008923970718318670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192074417) (lf 7674485122781442850828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10773132750418740527108) (lf 1080953531236483100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 9297942725255005323292) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1130512367516958732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958569) (lf 9076545759876487626766) (lf 958569) (lf 958569)))) (node (node (node (lf 2617319431) (lf 3162391) (lf 7674638259462424887334) (lf 2617319431)) (node (lf 130304812884133) (lf 1144019869408149568) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 9371810775139363586092) (lf 14027399305) (lf 14027399305)) (node (lf 15906676901) (lf 1044931880975925296) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3457353) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096337) (lf 9371846809433940754486) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 7674476113383164837896) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 221195) (lf 10469531676) (lf 221195) (lf 221195)) (node (lf 12953526453) (lf 138551351017536) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 6494001588452941152268) (lf 16577880275) (lf 16577880275))) (node (node (lf 10847144907794593103878) (lf 1008893184392585246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 9371864809538799108124) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1130494775464869902) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 9076626824669780443150) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 9002902917461288992816) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 1080976068271767619) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162573) (lf 9298167914032467279916) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1130533261190987832) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 109962706092076) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9371864829330008408128) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 6494001586253917896712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551816850382935736334) (lf 13690830915) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 139651667968076) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 891797947497889800) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980628) (lf 9002839847275296391180) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15637733513) (lf 1080958479508570156) (lf 15637733513) (lf 15637733513)) (node (lf 680003) (lf 7084333437505344225310) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 792718756500865044) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443678942) (lf 9003056021156922195982) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 8389402689) (lf 7674638250666331865110) (lf 1204357)) (node (lf 11611234443) (lf 1008905279020367907) (lf 11611234443) (lf 11611234443)) (node (lf 117661167575174) (lf 1134993975838097438) (lf 117661167575174) (lf 117661167575174)) (node (lf 876645) (lf 1130538756467507222) (lf 876645) (lf 876645))) (node (node (lf 5167620109) (lf 3244337) (lf 7969930297422576746566) (lf 5167620109)) (node (lf 62126769446959) (lf 1080987063388209219) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 7822320302841473335342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1130538760359821392) (lf 7449976939) (lf 7449976939))) (node (node (lf 954848892909928580) (lf 3309923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416725) (lf 8855446071655795523656) (lf 16443416725) (lf 16443416725)) (node (lf 7584210993) (lf 8560226073697495678984) (lf 7584210993) (lf 7584210993))) (node (node (lf 15033958558) (lf 819740898585133084) (lf 15033958558) (lf 15033958558)) (node (lf 8389107741) (lf 139654083887216) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 738675560435449868) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 7674521152677973508110) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 7674674287159932289060) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 105564055650368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 9297942734051098345516) (lf 14027399367) (lf 14027399367)) (node (lf 7315726437) (lf 1062940781927301158) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3522875) (lf 9003056057440805912656) (lf 1171471)) (node (lf 16174817457) (lf 105563585773596) (lf 16174817457) (lf 16174817457)) (node (lf 5436465229) (lf 7822284277342989189172) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091627) (lf 1130537662727225452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1135030259721961550) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 6493920523659648335884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12148121765) (lf 1144003926019784732) (lf 12148121765) (lf 12148121765)) (node (lf 8523358271) (lf 9297978754052024352796) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 1130522263121756172) (lf 8389402717) (lf 8389402717)) (node (lf 7852597305) (lf 7969786151448175050766) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 9076689888258703278118) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 109956397858883) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 7896125292435443646508) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1071953478740197424) (lf 1892455) (lf 1892455))) (node (node (lf 3288457225) (lf 3457357) (lf 3288457225) (lf 3288457225)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 8855401025763917086774) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 6493893499862860808200) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269899) (lf 11543273516) (lf 1269899) (lf 1269899)) (node (lf 1007677) (lf 116561655005256) (lf 1007677) (lf 1007677)) (node (lf 9076770979996205891734) (lf 698134917183275016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 6789194529629104635916) (lf 2007157) (lf 2007157))) (node (node (lf 11745419399) (lf 1144003926154002462) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 1144000075715428380) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 9076689875064563744782) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4899020807) (lf 3211559) (lf 8560262124484747264048) (lf 4899020807)) (node (lf 96218744414351) (lf 116553870327875) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 7379508373079091216430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 936857584546742342) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 1135012667535769664) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 6789194527430081380360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572064459407374) (lf 14362001475) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 16107044942) (lf 1466523) (lf 1466523)) (node (lf 123159866687700) (lf 972862740790706184) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041811574325428) (lf 8707754992490189996044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416491657) (lf 1144008871808360492) (lf 12416491657) (lf 12416491657)) (node (lf 15369674957) (lf 9297942726354516951070) (lf 15369674957) (lf 15369674957)) (node (lf 15101321375) (lf 1130531059751780372) (lf 15101321375) (lf 15101321375)) (node (lf 9408965512754617893054) (lf 8707800032884510294036) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 7584096321) (lf 8560181045397803286550) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1144013272338382900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9371909846634584522782) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 936838892849070116) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3522869) (lf 8560262136579375169606) (lf 112710479093899)) (node (lf 7583703085) (lf 1144037459110920259) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806735) (lf 1080959575597367342) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1130533263338471512) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 3342697) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669491) (lf 112162266251316) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 1135019264605536332) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194609) (lf 8707836055084459556872) (lf 7584194609) (lf 7584194609))) (node (node (lf 352291) (lf 918823944650850332) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 8264852999531353325596) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 792710503452598284) (lf 1827019) (lf 1827019)) (node (lf 7986913369) (lf 7674584203072756809742) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11074117765) (lf 3457291) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 130304007577771) (lf 963875884313002048) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013063) (lf 9297969755648862617644) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693605) (lf 1130538757541249062) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863667727) (lf 3440961) (lf 8707908156658962727000) (lf 43433863667727)) (node (lf 3691405331) (lf 116558702215196) (lf 3691405331) (lf 3691405331)) (node (lf 6510223439) (lf 1008905279020580916) (lf 6510223439) (lf 6510223439)) (node (lf 139104127639725) (lf 1130538762238869612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851410) (lf 3473789) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 139650191573046) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 9002677717688710758412) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99517413499013) (lf 810734798842003486) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1130533258238197772) (lf 6241820701) (lf 6241820701)) (node (lf 729145) (lf 9002803819577788989454) (lf 729145) (lf 729145)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9076861025044543668262) (lf 9597689991)) (node (lf 1433647) (lf 1135017065582231619) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1008900880974069804) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435924489) (lf 3408207) (lf 5435924489) (lf 5435924489)) (node (lf 64324987297813) (lf 123155906297886) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 9371954895824997842998) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298226494919463764140) (lf 8707502788712033533960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 138551887888456) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 1130485978969063432) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 8560081960708442816524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11879637157) (lf 864785697394393132) (lf 11879637157) (lf 11879637157)) (node (lf 12953575609) (lf 8855446047466539712540) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 972862741193359374) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 8781587005880947834894) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1138699) (lf 3326247) (lf 9076843016143592292400) (lf 1138699)) (node (lf 131403384938639) (lf 138546787237955) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 7896026214343152943150) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623764) (lf 9371900858127027437632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144046262788374758) (lf 8707655911099364409352) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12819095695) (lf 16107044899) (lf 12819095695) (lf 12819095695)) (node (lf 2056347) (lf 123159530176596) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 1062934733338279944) (lf 778333) (lf 778333)) (node (lf 7986667575) (lf 8707800028486463782924) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637881009) (lf 900815587818102830) (lf 15637881009) (lf 15637881009)) (node (lf 125358017413252) (lf 9297978755151535980574) (lf 125358017413252) (lf 125358017413252)) (node (lf 1843297) (lf 1130538756333289492) (lf 1843297) (lf 1843297)) (node (lf 8523849793) (lf 9076861015148939018260) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 729663413244969092) (lf 3219847) (lf 8707836062781040951318) (lf 729663413244969092)) (node (lf 24741897609229) (lf 1008906378532118582) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745223) (lf 9298239963929923944478) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3522871) (lf 8707908146763358076998) (lf 112711552835717)) (node (lf 106114751783085) (lf 1144046255204073539) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364581849158054887438) (lf 8265105211006091182126) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 131953475846196) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 9371909871923351961676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 9076861008551869251592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 963856087936163868) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7895981168451274506268) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 828747552983023628) (lf 2056403) (lf 2056403)) (node (lf 974905) (lf 7305658328797149446158) (lf 974905) (lf 974905)))) (node (node (node (lf 1351813) (lf 3490065) (lf 9076734923155465437220) (lf 1351813)) (node (lf 97318390243469) (lf 1080969474624847936) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 7822284272944942678060) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 936845489918836784) (lf 1908965) (lf 1908965))) (node (node (lf 86871016292486) (lf 3162439) (lf 9076861061328427384936) (lf 86871016292486)) (node (lf 16308936883) (lf 138548935098396) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 9298167918430513791028) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 5239505895649074839560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 1405158271937331252) (lf 116561118134336) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164759) (lf 8855446079352376918102) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 7305649320498383061004) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30239724199943) (lf 89620801503262) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 7896125283639350624284) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 698140415144149006) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 7969822180245194080270) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 9002839867066505691184) (lf 10134610055)) (node (lf 61026049777679) (lf 963882476215304259) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 8265105209906579554348) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1130517868027969592) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023082331226124) (lf 3375445) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 7822338327135587500096) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 7305586267904576503816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12684861581) (lf 12886237248) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 792718755695558664) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461525) (lf 9076590794773249785868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416589991) (lf 94563235029036) (lf 12416589991) (lf 12416589991)) (node (lf 12953526449) (lf 6420241643651337650206) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 1071941932995690510) (lf 6376054863) (lf 6376054863)) (node (lf 8523800687) (lf 8707836058382994440206) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13624254603) (lf 3506477) (lf 8781541992974418231352) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1080980466318344259) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832771277) (lf 9371765740242601426990) (lf 14832771277) (lf 14832771277)) (node (lf 16175145191) (lf 1130537660177088582) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182981046450943836164) (lf 3375457) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 9371954901322555981888) (lf 16443416787) (lf 16443416787)) (node (lf 1144046262788341934) (lf 9002839845076273135624) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12953313437) (lf 16912449603) (lf 12953313437) (lf 12953313437)) (node (lf 4362575917) (lf 123159664394326) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 1098963530357309448) (lf 761883) (lf 761883)) (node (lf 140204310323415) (lf 8707908114877520871436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1044936280432230564) (lf 1080959579020197934) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 7896107270340352737310) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 1130500273559961622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523751521) (lf 7305658333195195957270) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1024065) (lf 9076545764274534137878) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 864790095440904244) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 963857187447881758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 1062934734277804054) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155085) (lf 3506479) (lf 9076734934150581715000) (lf 1155085)) (node (lf 3288719405) (lf 1135024762163740739) (lf 3288719405) (lf 3288719405)) (node (lf 15906611405) (lf 8855301942174068244526) (lf 15906611405) (lf 15906611405)) (node (lf 16175145161) (lf 1130533262801600592) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670533) (lf 3539297) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 8855392028460266979400) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 8707754990291166740488) (lf 7584211049) (lf 7584211049))) (node (node (lf 15033680028) (lf 774708756574732316) (lf 15033680028) (lf 15033680028)) (node (lf 8389107765) (lf 138553498501216) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 698139315498287116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 6493929531958414721038) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 59926672416781) (lf 900825483422752832) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 783720898397323308) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1130517866820010022) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3440955) (lf 8707836094666878156880) (lf 918828892453707914)) (node (lf 12953460909) (lf 95667980976156) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 9372026949020989390894) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792429613) (lf 1071986464089030764) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 1080981565829988430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507191877809) (lf 7969633027961332547596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773348927599370608674) (lf 1080949679992627228) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 8264952078723155656732) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 936833944040112140) (lf 1810525) (lf 1810525)) (node (lf 958553) (lf 6789194530728616263694) (lf 958553) (lf 958553)))) (node (node (node (lf 4764803079) (lf 3277079) (lf 7305739406784581795878) (lf 4764803079)) (node (lf 130303739076749) (lf 1144019866924638272) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 7527172396562072010796) (lf 15638143177) (lf 15638143177)) (node (lf 2007269) (lf 1130531061630828592) (lf 2007269) (lf 2007269))) (node (node (lf 1006739465) (lf 3375437) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 8265060179407863906358) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590573) (lf 7969624018563054534664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286299) (lf 10940039198) (lf 1286299) (lf 1286299)) (node (lf 105565532897460) (lf 139650862661696) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 9372026976508780085344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 7674593209172499939340) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144912192639614982) (lf 1080950779504255006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 1008892084881047580) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 792718756098211854) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 7674737325460087685134) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 7969930285327948841008) (lf 13356032135)) (node (lf 97318524477583) (lf 1135019264605519939) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504266) (lf 9371954890327439704108) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638257831) (lf 1130534360702631992) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 963875879145553984) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 7305658325498614562824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960965571011592206) (lf 639043) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 14227767374) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 1130512367248523272) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980596) (lf 7674737324360576057356) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416589989) (lf 1080958476085649452) (lf 12416589989) (lf 12416589989)) (node (lf 14295867593) (lf 7895990176750040891422) (lf 14295867593) (lf 14295867593)) (node (lf 8523603999) (lf 1130504671472320532) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678910) (lf 9076861011850404134926) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 925793) (lf 9076590800270807924758) (lf 1335429)) (node (lf 15772000427) (lf 1008905283517022260) (lf 15772000427) (lf 15772000427)) (node (lf 126457260597382) (lf 8265096195010743402526) (lf 126457260597382) (lf 126457260597382)) (node (lf 827459) (lf 747687708499165220) (lf 827459) (lf 827459))) (node (node (lf 5167751181) (lf 3375413) (lf 8560226107782356140102) (lf 5167751181)) (node (lf 7583703087) (lf 1135030262339436640) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806795) (lf 8855337970971087274030) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040960235) (lf 1044953871208480856) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248530) (lf 3178857) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 9372081006510169096264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194665) (lf 8707800026287440527368) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033958556) (lf 864780749122306076) (lf 15033958556) (lf 15033958556)) (node (lf 12953559221) (lf 139654889193596) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 7969669057857863204878) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 105558351306816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 9371729710346070769708) (lf 14564270279) (lf 14564270279)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3350935) (lf 9076843033735778336848) (lf 3154370575)) (node (lf 1080969475564880044) (lf 109961632350236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412361) (lf 9298023803242437673012) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 1108015258624950299) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 1144037459110920270) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 6789068428839538032652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11611185285) (lf 1144000075715338268) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 9371765730346996776988) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1044920335097200652) (lf 6510321693) (lf 6510321693)) (node (lf 7852466233) (lf 8560081961807954444302) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 8707800042780114944038) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 954873077803057219) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 8265060173910305767468) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 1130534360165761072) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940873) (lf 3490125) (lf 5435940873) (lf 5435940873)) (node (lf 31339638464533) (lf 10603839518) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 9371909859828724056118) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167084) (lf 6789041405042750504968) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286173) (lf 11677319203) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 698136016694919176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 7305703363693911605260) (lf 8389566549) (lf 8389566549))) (node (node (lf 15503581351) (lf 1144001175226966046) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 8265096193911231774748) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 1130512367651176462) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 7969930266636251168782) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188989884648439812) (lf 3227943) (lf 9002983982254581809200) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 117653516173379) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 8264952088618760306734) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781959) (lf 1130517868967493702) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262711230546) (lf 1144019866924728384) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140203907735727) (lf 7305703361494888349704) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546511) (lf 15033172003) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 16912449614) (lf 2056371) (lf 2056371)) (node (lf 119311374647496) (lf 1130522262853320712) (lf 119311374647496) (lf 119311374647496)) (node (lf 2023543) (lf 9076689873965052117004) (lf 2023543) (lf 2023543))) (node (node (lf 15637880997) (lf 819750794189783086) (lf 15637880997) (lf 15637880997)) (node (lf 14295867525) (lf 7084360459103108497438) (lf 14295867525) (lf 14295867525)) (node (lf 17114587351) (lf 1062934734143586324) (lf 17114587351) (lf 17114587351)) (node (lf 1040509) (lf 8707836061681529323540) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 9076689879462610255894) (lf 1204363)) (node (lf 1417261) (lf 1144013269854871604) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 8855446048566051340318) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1130517866685792292) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3359031) (lf 8707836089169320017990) (lf 112711552835723)) (node (lf 7583834161) (lf 1135039058432458864) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 1135002771931119662) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1130534362850115672) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 12080234548) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1144026463994495052) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584161873) (lf 8707908112678497615880) (lf 7584161873) (lf 7584161873))) (node (node (lf 1351843) (lf 918820090991370268) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7379472334386467536924) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 792718755963994124) (lf 2056415) (lf 2056415)) (node (lf 7986913337) (lf 7969732108252646506510) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1155205) (lf 3375377) (lf 8707800041680603316260) (lf 1155205)) (node (lf 95119232770189) (lf 963875879145463872) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 7527091331768779194412) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1130504673351368752) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3473729) (lf 9076843038133824847960) (lf 96217938911371)) (node (lf 7717969971) (lf 117658213859356) (lf 7717969971) (lf 7717969971)) (node (lf 7583965263) (lf 8265096207105371308084) (lf 7583965263) (lf 7583965263)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870385950048390) (lf 3539325) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 109964048269376) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 9298167936022699835476) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 6493929530858903093260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 125906229502117) (lf 864777994370547742) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 9371810766343270563868) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1130534357749841932) (lf 8389369933) (lf 8389369933)) (node (lf 7047159865) (lf 9076590795872761413646) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 7305739412282139934768) (lf 10134560903)) (node (lf 26941189316623) (lf 1144024264971190339) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1135001672419491884) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 1130538758212337712) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436219405) (lf 3457359) (lf 5436219405) (lf 5436219405)) (node (lf 93089501971846011145191444) (lf 131951999451166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 8855337980866691924032) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007367613317292) (lf 9002650693891923230728) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478164998020038606860) (lf 12080144436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 139651399532616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 738675560167014408) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 8707655913298387664908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416508069) (lf 864785690951942188) (lf 12416508069) (lf 12416508069)) (node (lf 12953575601) (lf 9298167905236374257692) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 1130522263255973902) (lf 6510338127) (lf 6510338127)) (node (lf 1139548160517701820) (lf 9002947934765865107470) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 80396297311661228071944203) (lf 3375405) (lf 9076861030542101807152) (lf 80396297311661228071944203)) (node (lf 7010555477762724118670) (lf 139646433083459) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480331) (lf 8264961095818015064110) (lf 15906480331) (lf 15906480331)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509573) (lf 3473755) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711230484) (lf 9371909865326282195008) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372026984762366017710) (lf 7305739390291907379208) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14966579343) (lf 16107462768) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 131955623329876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 8560262104693537964044) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637815433) (lf 95662746656814) (lf 15637815433) (lf 15637815433)) (node (lf 125358554284164) (lf 864777995108745246) (lf 125358554284164) (lf 125358554284164)) (node (lf 6510338137) (lf 747682760361295894) (lf 6510338137) (lf 6510338137)) (node (lf 1040497) (lf 7674584207470803320854) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 8707908120375079010326) (lf 1089541)) (node (lf 59926403964965) (lf 1080963973643788342) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964745) (lf 9372026940224896368670) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1130500274633703462) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3277113) (lf 9003056051943247773766) (lf 112711552966797)) (node (lf 132503030849709) (lf 1144052854756982908) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 8855401021365870575662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478765) (lf 1130533264412213352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256632915856606773254) (lf 3482023) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 8855446073854818779212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107217) (lf 6051171644292049518604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351717) (lf 1008892084880695324) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 8264916049926136627228) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 828739305504964620) (lf 1728667) (lf 1728667)) (node (lf 7986815065) (lf 7674593210272011567118) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1105927) (lf 3522833) (lf 8707908128071660404772) (lf 1105927)) (node (lf 130304007577765) (lf 1080969471201927232) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 7896071249239915102252) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1130517867491098672) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3260743) (lf 9076870070726705397868) (lf 95667109314694)) (node (lf 12282388627) (lf 139648446742556) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 9371954894725486215220) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091597) (lf 6493884492663606050824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 9298167937122211463254) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 7674584201973245181964) (lf 16577896691) (lf 16577896691))) (node (node (lf 56628540203047) (lf 86866653634590) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 8265060165114212745244) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1130485979371716622) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 8560117990604973473806) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 7674737344151785357360) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 1008918477656555596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 8855401020266358947884) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1130522266074546232) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023082331226120) (lf 3391829) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 7896125303430559924288) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 8707538817509052563464) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14832345229) (lf 12885450816) (lf 14832345229) (lf 14832345229)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 1130500272620437512) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 7674674273965792755724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15637815463) (lf 963864884029186092) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 7527046288075924013086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 1130534357884059662) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8781623034677966864398) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11476787339) (lf 3359023) (lf 7969930289725995352120) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1135023662652096579) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513101) (lf 7379562416274619760686) (lf 15906513101) (lf 15906513101)) (node (lf 15638257865) (lf 1130538759688732742) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3408225) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 112161863598126) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916693) (lf 9298239982621621616704) (lf 14295916693) (lf 14295916693)) (node (lf 1144045712696983726) (lf 9076626821371245559816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15100797085) (lf 17046986878) (lf 15100797085) (lf 15100797085)) (node (lf 4362575901) (lf 131955757547606) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 1130537656016338952) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 9003056020057410568204) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1044931881714614408) (lf 1080959575597277230) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630687948871) (lf 8855337962174994251806) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321433) (lf 1130504671606538262) (lf 15101321433) (lf 15101321433)) (node (lf 8523751489) (lf 7674593214670058078230) (lf 8523751489) (lf 8523751489)))))) (node (node (node (node (node (lf 1106053) (lf 8389533793) (lf 6789194535126662774806) (lf 1106053)) (node (lf 3154485291) (lf 864790088998453300) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 1008893184392675358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764496) (lf 1130534358420930582) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1946263563) (lf 3522863) (lf 9002983986652628320312) (lf 1946263563)) (node (lf 62125695688749) (lf 1144031961552699459) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832738445) (lf 9298023799943902789678) (lf 14832738445) (lf 14832738445)) (node (lf 1080992019110461640) (lf 1130534362313244752) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136348821) (lf 3162467) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482325) (lf 9298113886230101524552) (lf 16443482325) (lf 16443482325)) (node (lf 62129856913489) (lf 9002902895471056437256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123158188507292) (lf 783715955829489692) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094009373) (lf 139653010145376) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 6789077437138304417806) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 33538124849165) (lf 918839888039215168) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745161) (lf 7895990184446622285868) (lf 57730333745161) (lf 57730333745161)) (node (lf 1089999768121016482) (lf 1130522264866586662) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7527046286980775231620) (lf 3473723) (lf 9076770976141740277840) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 98966515908636) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 9372080992216517935150) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 12214452278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1144031961552699470) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 8559928838321111941132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348923200854310916) (lf 1134996726765027356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 9371756723147742019612) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 1130517865075179532) (lf 6510321749) (lf 6510321749)) (node (lf 958521) (lf 7305703364793423233038) (lf 958521) (lf 958521)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 7674737338654227218470) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 918844280247222339) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270217) (lf 8855337969871575646252) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 1062946279485440048) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288457229) (lf 3391821) (lf 3288457229) (lf 3288457229)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 1008906378532208694) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307497500845) (lf 8559919828922833928200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302683) (lf 10603749406) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 112163608428616) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 9372081019704308629600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 7969741114352389636108) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811120685952352403462) (lf 1134996726899245086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 1080949679992717340) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1130500273023090702) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 7969885230639977381902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 8560226095687728234544) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 1144026466477916236) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458444) (lf 9298239971626505338924) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 11543363628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 1008911876090347584) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192090799) (lf 7674593206973476683784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551960982613777399830) (lf 14228414548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 14362001486) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 936833943771676680) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513849524) (lf 7969885229540465754124) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11879620745) (lf 1135001675037114412) (lf 11879620745) (lf 11879620745)) (node (lf 15369609417) (lf 8264925058224903012382) (lf 15369609417) (lf 15369609417)) (node (lf 15101321431) (lf 1130512368053829652) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443547838) (lf 7674584206371291693076) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138823) (lf 925761) (lf 7305739397988488773654) (lf 1138823)) (node (lf 11745452171) (lf 1008905279020490804) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789254) (lf 8265105202209998159902) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 827427) (lf 792723704772952100) (lf 827427) (lf 827427))) (node (node (lf 42334217805837) (lf 3391797) (lf 8707800060372300988486) (lf 42334217805837)) (node (lf 4362477613) (lf 1135030259721961539) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806791) (lf 8265060175009817395246) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1130531064315183192) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 3211625) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 963882476215320652) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 9002947931467330224136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 864776894858919964) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 6346391615862070296604) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 974965) (lf 9076473702282449567758) (lf 974965) (lf 974965)))) (node (node (node (lf 1122437) (lf 3326217) (lf 8707755005684329529380) (lf 1122437)) (node (lf 90673421238057828838834188) (lf 954868685058244672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 7527082324569524437036) (lf 15638012103) (lf 15638012103)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301854223) (lf 3375425) (lf 9003074071839315427408) (lf 5301854223)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 918833285265195060) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873069) (lf 1108015261108060268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653084887) (lf 1144052852273938510) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587536) (lf 7674512144379207122956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15369347237) (lf 774708756708950046) (lf 15369347237) (lf 15369347237)) (node (lf 4228309023) (lf 864776895597117468) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1130531059214909452) (lf 6241820749) (lf 6241820749)) (node (lf 860249) (lf 8707655914397899292686) (lf 860249) (lf 860249)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 8707836071577133973542) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 963880277192015939) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 8855355984270085161004) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 1098975076504469552) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219407) (lf 3539277) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864357) (lf 116558836432926) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 8855446061760190873654) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 7674485120582419595272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478020865789331144716) (lf 11678277678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 7674638245168773726220) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503646887) (lf 783720904101576748) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 8855401011470265925660) (lf 4362543153) (lf 4362543153)) (node (lf 9298167940976408625308) (lf 936833944174329870) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054703836) (lf 8560226076996030562318) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13490004103) (lf 3260711) (lf 9076770958549554233392) (lf 13490004103)) (node (lf 131403384971407) (lf 131948912164931) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504204) (lf 7084369475098456277038) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16577781927) (lf 1130522267014070342) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 3359067) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 131952938975276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731860) (lf 8855392024062220468288) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140203773485231) (lf 7674638242969750470664) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095703) (lf 15033720928) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 17046683726) (lf 1400987) (lf 1400987)) (node (lf 123159866687688) (lf 1044920334828765192) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 7969930265536739541004) (lf 8523800663) (lf 8523800663))) (node (node (lf 15637717129) (lf 864786796906020910) (lf 15637717129) (lf 15637717129)) (node (lf 125358554317000) (lf 8264952079822667284510) (lf 125358554317000) (lf 125358554317000)) (node (lf 14967038111) (lf 1130534358286712852) (lf 14967038111) (lf 14967038111)) (node (lf 8523849841) (lf 9002983966861419020308) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 8560226081394077073430) (lf 1335435)) (node (lf 26941055131685) (lf 864791188510081078) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 9298167906335885885470) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3408183) (lf 9002983994349209714758) (lf 95118293049477)) (node (lf 11216124835161333678124) (lf 1135039055815114819) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929465414) (lf 1144009971320078382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1130537661385048152) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836371475) (lf 3162479) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 8265096220299510841420) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161841) (lf 9003056017858387312648) (lf 7584161841) (lf 7584161841))) (node (node (lf 1368227) (lf 85767142006812) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 792710508485935116) (lf 1826971) (lf 1826971)) (node (lf 974953) (lf 6494001589552452780046) (lf 974953) (lf 974953)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 8781587017975575740452) (lf 11074183301)) (node (lf 130303739125925) (lf 1008911880586788928) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 8264961094718503436332) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 891809493645049904) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3522881) (lf 9076861052532334362712) (lf 96217938911367)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 9371909858729212428340) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 1130538762373087342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386419851398) (lf 3359103) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 9371954912317672259668) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 6493992581253686394892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8412526040113556504708) (lf 900806791725080606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1130537656284774412) (lf 6241755165) (lf 6241755165)) (node (lf 13872483031964266987576) (lf 7305739393590442262542) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 7674674293757002055728) (lf 11208302727)) (node (lf 61026184060967) (lf 112155421147203) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181295691) (lf 8265096202707324796972) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 891813889544077368) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219401) (lf 3490127) (lf 5436219401) (lf 5436219401)) (node (lf 93091568025198314593337380) (lf 138549069316126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9298059838636526469184) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8707529810309797806088) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 13690847308) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 747682759421771784) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 8781442889593360089100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11208532105) (lf 918828892922937388) (lf 11208532105) (lf 11208532105)) (node (lf 12953559225) (lf 9371954881531346681884) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 9076734911060837531662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597722763) (lf 3391789) (lf 7674737348549831868472) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 963886874261880899) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 8855256906177794457646) (lf 13758980237) (lf 13758980237)) (node (lf 7584161865) (lf 1130533262130511942) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 100067235512366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368595) (lf 8855446067257749012544) (lf 14564368595) (lf 14564368595)) (node (lf 1080995317913796782) (lf 7674674271766769500168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 122606218043535) (lf 16107044931) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1071941932593037320) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 8707836057283482812428) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880969) (lf 1008901984982138926) (lf 15637880969) (lf 15637880969)) (node (lf 125358554316932) (lf 7896071241543333707806) (lf 125358554316932) (lf 125358554316932)) (node (lf 6510321745) (lf 1130494776001740822) (lf 6510321745) (lf 6510321745)) (node (lf 1040481) (lf 6494001593950499291158) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 9076861016248450646038) (lf 872488965)) (node (lf 33538393350181) (lf 1135007169977540662) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 9372080983420424912926) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 1130504672680280102) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3309881) (lf 9076843028238220197958) (lf 774704907278172292)) (node (lf 12953460911) (lf 1144052852273938499) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929432590) (lf 8855446057362144362542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 1130534363923857512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777031044682629126) (lf 3359091) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 9298167931624653324364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 6493893502061884063756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29140078338053) (lf 1008895937198424092) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 9371720694350722990108) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 1130504670935449612) (lf 2056395) (lf 2056395)) (node (lf 7986815033) (lf 7969741115451901263886) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 9076861023945032040484) (lf 1006706695)) (node (lf 103915728511117) (lf 1135012670153392192) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 8265006130714777223212) (lf 14564335817) (lf 14564335817)) (node (lf 16443613413) (lf 972874286937866288) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988618) (lf 3293511) (lf 9076897092324469669996) (lf 95668115988618)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 7583965261) (lf 900819986267308086) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 6789032397843495747592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253979) (lf 3506559) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 123158187999296) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 9371954913417183887446) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 8560027917512914272268) (lf 16443662547) (lf 16443662547))) (node (node (lf 10846928735012479320070) (lf 954849988058832926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 8855355975473992138780) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 8781478919489890746382) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 7969885249331675054128) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 1008918473160097859) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128656552321162) (lf 9371909854331165917228) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040927463) (lf 1130531062167699512) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331209736) (lf 3424597) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573461) (lf 100067101294636) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 8265060184905422045248) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 7674584199774221926408) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 8117414155484147122316) (lf 13423108168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 131955086458956) (lf 2056381) (lf 2056381)) (node (lf 5973385289) (lf 828747552714588168) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 7969822179145682452492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416508041) (lf 1008900885470511148) (lf 12416508041) (lf 12416508041)) (node (lf 581699) (lf 8264916051025648255006) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1130538755930636302) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 9002983963562884136974) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13624270987) (lf 3408175) (lf 8560226100085774745656) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1144030862041055299) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432077) (lf 864786791201767470) (lf 14027432077) (lf 14027432077)) (node (lf 132506789388489) (lf 1130522267685158992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 11677581358) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007239381) (lf 9372026958916594040896) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 15101075615) (lf 17046683715) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 138552827412566) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 1107970729612066824) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 9076861010750892507148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1044936279761125512) (lf 1135002774548742190) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47834057990151) (lf 9298059819944828796958) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321425) (lf 1130512368188047382) (lf 15101321425) (lf 15101321425)) (node (lf 8523620417) (lf 7969741119849947774998) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 1138821) (lf 8389533761) (lf 7305703369191469744150) (lf 1138821)) (node (lf 11745468587) (lf 98961281540148) (lf 11745468587) (lf 11745468587)) (node (lf 126458200129735) (lf 1080950779504345118) (lf 126458200129735) (lf 126458200129735)) (node (lf 843877) (lf 1130537656955863062) (lf 843877) (lf 843877))) (node (node (lf 3020136461) (lf 3178801) (lf 9076861034940148318264) (lf 3020136461)) (node (lf 4362477615) (lf 1080987066810892384) (lf 4362477615) (lf 4362477615)) (node (lf 15906480269) (lf 900815588220796974) (lf 15906480269) (lf 15906480269)) (node (lf 1925227) (lf 1130537660848177232) (lf 1925227) (lf 1925227))) (node (node (lf 810733704834072708) (lf 3195235) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 138550143057966) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803989) (lf 9298122893429356281928) (lf 14832803989) (lf 14832803989)) (node (lf 62129856913457) (lf 7969930263337716285448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123158188507292) (lf 810737553593761820) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107757) (lf 138554572243056) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 7305586271203111387150) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9002803831672416895012) (lf 9463472261)) (node (lf 59926403915789) (lf 918839882200670272) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098593321030) (lf 8264925065921484406828) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3506491) (lf 8707908152260916215888) (lf 918828892453707908)) (node (lf 132504104607917) (lf 100066027552796) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 8264961099116549947444) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 1099008061853302892) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1080987063388209230) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507057856689) (lf 9002650696090946486284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773348927598900822020) (lf 1134992876326379548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 8264961085922410414108) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 972862741059141644) (lf 6510321741) (lf 6510321741)) (node (lf 7852597337) (lf 7674638246268285353998) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 7969885243834116915238) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 109962102161480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 7822338316140471222316) (lf 15638012041) (lf 15638012041)) (node (lf 1876133) (lf 1130533260654116912) (lf 1876133) (lf 1876133))) (node (node (lf 5435940877) (lf 3440973) (lf 5435940877) (lf 5435940877)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 8265105215404137693238) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 8707493781512778776584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 13422411848) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 129752774959212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 8560036924712169029644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282355879) (lf 1134993975838007326) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 1134992876326469660) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1130504671069667342) (lf 16980353229) (lf 16980353229)) (node (lf 8389566573) (lf 8560181040999756775438) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1122313) (lf 3162407) (lf 8707800048277673082928) (lf 1122313)) (node (lf 131403519221903) (lf 1144026463994478659) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386380) (lf 9372080991117006307372) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911047) (lf 1130538758749208632) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1080969471202017344) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 8707610875103090622472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777399822) (lf 14227767363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 15033172046) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 1130517864806744072) (lf 123709622493385) (lf 123709622493385)) (node (lf 1103514964915290292) (lf 8560181039900245147660) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15637815461) (lf 1144008874291871788) (lf 15637815461) (lf 15637815461)) (node (lf 13758963845) (lf 8855220868584682405918) (lf 13758963845) (lf 13758963845)) (node (lf 17114603743) (lf 1130522263658627092) (lf 17114603743) (lf 17114603743)) (node (lf 1148555359906676926) (lf 9002803822876323872788) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 794689) (lf 7674674279463350894614) (lf 1204359)) (node (lf 15772016811) (lf 1080962874132160564) (lf 15772016811) (lf 15772016811)) (node (lf 126458200121478) (lf 8855401012569777553438) (lf 126458200121478) (lf 126458200121478)) (node (lf 106994141370981130044981282) (lf 1130500274499485732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3424565) (lf 9002947965552190685254) (lf 95118293049483)) (node (lf 62126769446957) (lf 1144037461594194016) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 1008901980485697582) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1062968269717995608) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 3309929) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 1008918473160114252) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584194641) (lf 8560262102494514708488) (lf 7584194641) (lf 7584194641))) (node (node (lf 319523) (lf 900805692213452828) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 7526983236581629083676) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 7986913385) (lf 6125057700878335901710) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10000375941) (lf 3358987) (lf 7969930278730879074340) (lf 10000375941)) (node (lf 97318390292621) (lf 954868679756505152) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 8264952087519248678956) (lf 13490512009) (lf 13490512009)) (node (lf 7852630117) (lf 1130537658029604902) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301985295) (lf 3408193) (lf 9076861048134287851600) (lf 5301985295)) (node (lf 3691421747) (lf 10469621788) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 8265060178308352278580) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 1108015258960576620) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963857191810515078) (lf 3416479) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 9371909876321398472788) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587504) (lf 8559955859918876213260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15369412773) (lf 783713201077731358) (lf 15369412773) (lf 15369412773)) (node (lf 8523341879) (lf 7896071240443822080028) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1062934733606715404) (lf 8389369941) (lf 8389369941)) (node (lf 860217) (lf 8781442890692871716878) (lf 860217) (lf 860217)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 8707908129171172032550) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 1080973869248479299) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 9298077842039919706156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 1130537658700693552) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288440841) (lf 3359055) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864341) (lf 117658348077086) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 9298167919530025418806) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368015970476) (lf 7969633025762309292040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478164980977407000588) (lf 11677491246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007679) (lf 131954818023496) (lf 1007679) (lf 1007679)) (node (lf 1777753) (lf 698140414741495816) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 7969786150348663422988) (lf 7852433461) (lf 7852433461))) (node (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 9371909845535072895004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 1130517865209397262) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 8707800029585975410702) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 109960357789828) (lf 3309863) (lf 9003056039848619868208) (lf 109960357789828)) (node (lf 105015105872015) (lf 138549404860494) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432139) (lf 7379517380278345973806) (lf 14027432139) (lf 14027432139)) (node (lf 15503777959) (lf 1044943973456347206) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 9298113881832055013440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 7969786148149640167432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579351) (lf 15033172035) (lf 14966579351) (lf 14966579351)) (node (lf 2056363) (lf 117661971955796) (lf 2056363) (lf 2056363)) (node (lf 123159866671304) (lf 1130531058946473992) (lf 123159866671304) (lf 123159866671304)) (node (lf 8523800631) (lf 8560226075896518934540) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416589961) (lf 864786790463569966) (lf 12416589961) (lf 12416589961)) (node (lf 116561924391044) (lf 8264961087021922041886) (lf 116561924391044) (lf 116561924391044)) (node (lf 17114587295) (lf 1130537656821645332) (lf 17114587295) (lf 17114587295)) (node (lf 8523849825) (lf 8707908119275567382548) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 8707800033984021921814) (lf 1335443)) (node (lf 59926672416811) (lf 100060793167926) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453641) (lf 9371954882630858309662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3424567) (lf 9076770970644182138950) (lf 112710479093893)) (node (lf 11879702701) (lf 1144046257687216240) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 1130538760896692312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129454063665) (lf 9003074032256896827400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400995) (lf 954848888547205148) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 774704903049543708) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 1130500272888872972) (lf 1728715) (lf 1728715)) (node (lf 974937) (lf 6789149494732342476814) (lf 974937) (lf 974937)))) (node (node (node (lf 1220741) (lf 3457297) (lf 9002947946860493013028) (lf 1220741)) (node (lf 130303739125901) (lf 1008911876090257472) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 7379562415175108132908) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 1130512369932877872) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3547567) (lf 9003074085033454960744) (lf 783713206178758790)) (node (lf 12148170899) (lf 131951865233436) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 8855446060660679245876) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823949) (lf 1130538762775740532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 12885540928) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 9372081013107238862932) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 6789140486433576091660) (lf 1990771) (lf 1990771))) (node (node (lf 1368103) (lf 918821190502998046) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8265042150715703230492) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1130538755796418572) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 7674674275065304383502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 61026184060943) (lf 954875276826345539) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 9298113870836938735660) (lf 5302214667) (lf 5302214667)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225005487863463944) (lf 3539279) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 918839882334961728) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 6124994647185017716744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537312397) (lf 12214362166) (lf 10537312397) (lf 10537312397)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1130494775062216712) (lf 6510288983) (lf 6510288983)) (node (lf 134706483601589) (lf 9002803818478277361676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15637733541) (lf 94568939372588) (lf 15637733541) (lf 15637733541)) (node (lf 12953559217) (lf 9372080982320913285148) (lf 12953559217) (lf 12953559217)) (node (lf 6510338079) (lf 1062934733740933134) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 8560262105793049591822) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11476770955) (lf 3457325) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1008922871206674499) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 9297978763947629002798) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 1130534361642156102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182836931262867980292) (lf 3318163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 105564793733166) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 9298167925027583557696) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374702) (lf 8560117987306438590472) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 139652204838996) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 135805995245751) (lf 9002983962463372509196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828759099600830600) (lf 1008901980485607470) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 8855301933377975222302) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 792718756635082774) (lf 6510288977) (lf 6510288977)) (node (lf 1040449) (lf 6789149499130388987926) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 7674593222366639472676) (lf 1409359877)) (node (lf 26941055082509) (lf 1144014371850010678) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 7379481350381815316524) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3359035) (lf 9076861042636729712710) (lf 918820095354028164)) (node (lf 16174686383) (lf 86871887822876) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644899552838074382) (lf 9298167915131978907694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 1130537662458789992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044238822162438) (lf 3424627) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 1135023662652096590) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074449) (lf 6789041407241773760524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 55528894341157) (lf 1008892084880957468) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 8264925057125391384604) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1663131) (lf 891797947766325260) (lf 1663131) (lf 1663131)) (node (lf 7986683961) (lf 8707610878401625505806) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 7305703377987562766374) (lf 1543577607)) (node (lf 130304007577741) (lf 1135012667535679552) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 9298023798844391161900) (lf 15638077641) (lf 15638077641)) (node (lf 1941733) (lf 1130522265537675312) (lf 1941733) (lf 1941733))) (node (node (lf 95668115988614) (lf 3342663) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 7583965257) (lf 8855337975369133785142) (lf 7583965257) (lf 7583965257)) (node (lf 132507057627309) (lf 7305541231908302716936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 221203) (lf 10940022812) (lf 221203) (lf 221203)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 9372026971011221946454) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 9002749775282748817420) (lf 16443662515) (lf 16443662515))) (node (node (lf 10847144912193109418018) (lf 963857187447791646) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 9002839848374808018958) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8707755012281399296048) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 1080976071694614604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 8855446056262632734764) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1062950677531951160) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3473749) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 105564659515436) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 9298077853035035983936) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 8707601867903835865096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 138552156323916) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 1130504670667014152) (lf 6510288969) (lf 6510288969)) (node (lf 134705544077493) (lf 8560117989505461846028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637880999) (lf 1008900880973979692) (lf 15637880999) (lf 15637880999)) (node (lf 614467) (lf 9297933719155262193694) (lf 614467) (lf 614467)) (node (lf 8523604047) (lf 1130494775867523092) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 8707908115977032499214) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13624500363) (lf 3440943) (lf 8781587028970692018232) (lf 13624500363)) (node (lf 1450033) (lf 1008923970718318659) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 7896071250339426730030) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145189) (lf 1130531063778312272) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449557) (lf 9372081002112122585152) (lf 16443449557) (lf 16443449557)) (node (lf 62129856946281) (lf 7969885227341442498568) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15101075613) (lf 734173611149213724) (lf 15101075613) (lf 15101075613)) (node (lf 4094074925) (lf 139652339056726) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 1130538755527983112) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 7674512145478718750734) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1044936280432230536) (lf 1135002771931029550) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98530627489893313900199942) (lf 918821190637289502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305049) (lf 1130522263792844822) (lf 15101305049) (lf 15101305049)) (node (lf 1024113) (lf 8560036930209727168534) (lf 1024113) (lf 1024113)))))))
set_option maxRecDepth 524288 in
private def p34702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141401f803b22be3ffc0678ff50f5a458a3cbc041007e00ec8af8fff1fee1e5c3d987a90f3a3ff480090030a5e19ac8b3479780760cac335916e8a7b1c8c37b4505819e03440208043007a00ec29e85051f86416c822816b1be5141629e8041008600f43ec8f9902d6033c81f803b1f4a02fc0b58505208e1ec4821831b0f2e4122282c603053a062227cc4f90a0a16827e3c5f1030d3e9629e8041008600f43ec91711f311f6629e80cf008600f43ec8fa50076453c0ed8fc722f60c5c1908fc8a2f7076c7e38195039e19b40ec8fc9a3063f228a7c53d019e010c01e87d91f4a076c0ec8fc71f6a1ecc8a78fc48fb300ec3ec4df384c602fa134c07b04d202da3ecd169038e450a29ec0cf01a2010401e803b1be61f648208f9b0a7a45e60b59177825e388600980b88a7b388c71085370a7a05ac8b491550b420a747cfc1890b7e06023ecc7d9008200f46f98dbf1b8200ec7cf47d99be6033c020803b02d645a48af910901724554009812f0a7a150429b87d922ee16823ecc7bf1c36389c71882671c5a1f64381829f171145de01d816b22d237cc0678041007a18040c481830b92133c150917aa2eb0af41b951658b82122283dc6610819404e15a83249be700ec33790131be53e3e215840c9be73e3c0ed8df306420c5c8b980d120f542ae01b810ca0f742ac83d907d0f36420a855d16521421e7c85551658f661e748525153859e40da6f9cf8f22e637cc0688069007a00ec891826303b607647db8fcd22ee2c82809c531081d3e3e068803d019e45cc7d39169038e45cc06780d1007a00ec8ba47e98f7e1fa244dc917113537ce17b80cf01a200fc0208043007a00ec7c78df31f0e401c7fc8263032a073c336866303b2404c808879d201937ce17b803f008200f401d8df320123fec8a991229be700fc020803d007645cc6f98ff51f0237d4214840908f2102c308866b2006459405f80bb02e6001c03e9186a2cb010401f803b22be3ffc3cd9163a2ca3ff27c7c2f7019e03440208043007a00ec7c791631f86416c822826322d5458e7c7916322f1462e0c98039003145e60208043007a45e47cc518988f61ca4267518787e6461626c85a0a2c73e3c17b80cf008600f401d819522c6073c336866322d23e947e48fc703b2460e3ce8fb4a2c73e3c0678043007a45e47d2803d0086453c8c19162a29f10f4301914ea307010c01e918303b63f1a8c1c03d00861ecc7e2517985ee45c601d91429f1f0bdc0688041007a00ec7c7912322e245a47cd517185ee448c8b48dc11b7e3e7e214840b0812184430c853d0a6e11e42d0846f08ba001c1f844798c0211e42654f8f85ee033c0688069008200f401d91791f1e450c7cd4f8f8106450c8bd8dc11b7e10a44ae829f052e45c45a78ae1010e022c5558b4508f63e7c34f822716a23e3c1ce8647007206d40ae82e90fa94606216915ca2ff18fc24183f4a2fb11ec39484cca2f738647ca8e1b085205ac05c91550816102400386110a7a14dc1f883f30b8216828bcc2f7019e034401e803b0cde45cc8ba826303b607647db8fcd007a00ec205917788561ecc7e55175a2863e9a8b9c03b0cde45ba48ac927122937666ed8dd90b4145c6300847909a545be214840aa2db191c01c83f0a2d705ac0968013016d217e494885ea2d305ac05e51678e761e1a8b2c6030862453a8b1c1d91f69458629884310811457e219915d8cc2102a8adc531086210328acc0e506e5455e01a82e90219450e0b5914281030524040515580fa02e28a9cf8904c63fea8a8c66f04e9453e14f84d0a29b175c2f08c50a297004c09b51499002319a895c3b907b521468958850a28f125c8a2c81f10ad450e05c8013025945062f587e6a27f1efc3f3513d8d161bc289dc7bf039e19a433687e8a27319bc2055137832a073a89ac38b07b544ce074812ca263038c096512f958a05ec554512d8296062a467c8cf225724dc47c40ff820603fc00c51298cd6103a893c17d02fe2a7a892c66f081d448e0ca866f039d448615183daa21f443c56b511f926e233a41fc917107d244e490891291231cec3b048239046224288ec5bd22370e5c88cc7bd0fa5445e47c88e3926e238a469c83911f5207e40f88d290eb24bc43a5115903a239a889c29d07b5444656b8b43221f05e455d510d853a0e3487a510b911e249442447e38f7e1f8a884c145029202e2883c20704e9441632f8684a207081c36281ad048d440631b87630c361a1287fc61b0c3e1bc287ec24506e6066c15682d4a1f719943c150f9832e06641b950f78aea20ec24d882311ad43d6103824aa1e7116c2d050f1800e02e2877c3a321ad43b605490eb903e20dc06c4847915e20e649788469043208441c50e983520e4c122488d925e2232873c4710b4143962a984d709dd438e1c385b72189438634f822aa1bf081c1c98372a1bb04ec2db8150a19715c486550db8352093286cc3a5074631ba86bc2af0619241632183f28df3249c43346f78dee186437c40bd817a003405f48b5904622d2442c8231109205640a89050c1d220648d888090f724dc43d50d581c60062869c4d90a1524b6497892ca1a3014405c50cf915a433649b885090b3240442c4935926e24d2865c575093543261c98246a18f208442650c58276021c0a990c381b24306423892f106942fe34b836d0b41) (ReplayFast.packedGroup 6 0x40d438c868b038e1bd2923c65f248e187c39b860f0dba40d438c86f4a4af495c928525b85fe496c2a08ff2a4c3077c814525f9072214a92ec20f06e5496e330842d081949660c786590612070a92bc1db24ae4092926c0372499495e3d283cd206e0ce431b873b0586495627f8766a4a7063c32d81c2a4a31e6481c524f8036007c7f285010c72493622183f2a497077c80f523b8cbe196c0c783dd104e20b4415923b125222ac47b8721120e22fc4379035248e1a2439b860ea493094c0e0524787ba063c32d81c308060bdc2868786a48b0944060523b8cb6063c1ee8827105a20ac49488ab11ee241c45f886f08060704286825124761e1a921c8bd245e070291dc61f0e6e1bd43078689206941161ee86570a22100a488d0330076244476e805700aa0144815901f208a3e4491d8419205e4854915524181c2046a91dc7ad205e485481b91dd124e242c33b87a90e1a40a40f79024a3bb063c8ee491192221044212902f24564826002864309fe0fca488d03300764824031805d203e3e4432880c90186409479d923b1fca007c488806aa4770014007800d1c2638440ab809f247611d4242902f0f6640a41ec818b030204242f491d6a41340cc01d902b241201ac3278910a47f22e4493923d904a01aa904c005001e007c9038fe502ae48ec8179209020d48ee002800f0a020422915c7a1206d244641688ab122248aa91cc23d045e0dca91bc665246b1e848b39036a467140c173810ca4631e143c38665200d48be47b886ea45b1e5481c522b8e1619da914c005001a18a48199227847e121c05052258cca1e2c29fc61f0df513ee8b9890a82df007c7f280e3240e006c7098e1102ae042427d850707c6027c03c85a10a7e05ba911c2550381487e0e481c7089e076c76e8411085a110c817921f206a40ac329804307ba409491184031172249c412806b0002481c0648f910a96057c0b592051fe5488e8158043204a14342898ff3244601ac90380c91f2205ac2a552238ca6010c41688ab117e10042498f9102d604c2910c2cf01f5487e76e902504e248760648f90a4371e0c37686248a974094064854a87ff0f740af88bb10520ffc03580ad240e152e8d38f908a9315242c7854aa273018c89c521989b2151a90bc73b0c86189290ac64309fe463a909c03f023e00040355211805e483e0ab91aaa41b0c248fd520b87b20602904c7b30f4e40a41739036a40f008400e8f3aa40b0f74201811d23d222ea901c5131695472632b8517080505be0b791c8a403243c03591ff91ee20aa195c66b00ae1032194c32906be0caa8fec027236d41260c69048a3f7063c8f851f98a6210328fbc009000a04b28fac005025d47ce0c781c1233201aa8f8c6510096070a8f7c18f01c20bfc0e191ed823e47ae43691e9922e210a17ac05d08150bc617a835705e1479e29784068ed310fc3b2c6390d090df61be837706f230c209ac58b0b0a0f0c3f24131826a003c09846d38ed218543b246cf8da6184c36751e586ba0d543f351e3926221de48d8876a3c31d343a78ceea3bf477c5b484a916b9477e25e84b316a9477643388b9038202bc8d051db840a097a8ecc6470369475e27d85a0a3ab01d404e51d38e761d8a8e8c73b0c861d8a18ac31506220dca8e7c6a1097a022c7b851cd8c8e06d407e8105003202441fa51cb877e0c8a8e4c0e3025d470e25991c2a38f1ebc7eb51c5918a24bc46851c3815e1b6c7e84d0f8966130425e8d0ea383022c5dd50458c9e194482241a5831a008c11381a4a37f038c08651bd820a0bba8ddc68b0da146e603a80b6a36f01d405047898e761d9a3c2c7850c361e228dac195236719b40e7446d877211b28d8c0bb041201d412648a986a622dc4544897924a225a8d7c7710eda2cc28d6c247049e082404f51ab80ea027a8d4c1490286027a26dc4db0e8d469e03a80b8a34b065c1048018a3470c040e151a18cb610061ee8400a33f0f740278402a33b0ad41b9519b832a19a431251998df220928cbc35b0b4124860f482449113248444451959172249c4124e21801e38828c9c423082a358a8c8c20704e5237649288dca31f11148c6c02d07e5461e31287c10e8216828c1c4430d0945ee69c84b11a45248e19a8b2e903b20744915173924e22e28b8c18d034945be029806ea2531f0489451638dea081c1b9514f84620dca894c73d0b414126165862d004a069a823c75d0fa1410e0718108a07f114c2d38464814f17bc1e487e68147028c00380a6a02b12ec06c50118f7e17ac3be87e4a01f04f41d880b102cd40363ac87530c491f4e3df83bd0bce1f9433283910b7a1f4c804c68b1fe9401e2f3900288db081c14c827888cf119c2ba846ca0071efc1de87e6a00314747ffd11510a93ff65c08b830fda2e127fdcb811706201c59e4ff78b8e1f4a7fac7bd0fa21f4c39d863d0c490446150872e8217042c00481109f9300dc1f748198006206440b4fa58d2211727ccc0610a8244a26f9c3c70fd11f6631c83ec8a0b18b40d24069819e00fc02080430a0a01a48038ff903b640440ec87af20191e5e1e187e280d3141406780d1007e010403490091ff6076c80a81d90f5e403a218c5030ad101a602091730a0a00fc01d803d1f02457c7ff80cf1fea01a43ec80bf02e21e5c1ec87ad1ffa180c2188b33101e2d323ecc04122e6)) (q (ReplayFast.packedGroup 6 0x152c7f9902b203e196c76e81c5007600140079199205e144c1ee84031172249c412806b0002007c90392051fca057c0ab83ff020d46667f9902b0a96407c76e81c500764662941c73b0f0146667098e1103e24504812914ba072033c45dd2851e75152e0ef81c5a056152c02a901f0cb6063c81480531fe60bfc0288f9107ba00ec8a5902f0a26100c45e88bb11ee245c4378843038a02ac090514b80aa0144029844d203e40a47f982ff1f222c840f9902504a6452c57c454ba056152c01d90291dba4664817901f22ee3fcc02c8f91251a4a0a8bbc51322ed152e2a58edca33340a401d919900be016480f8f91249e4a0e32d83dd23e601ac128825304b220b44159025206a22ac47b87210cba22fc43784032346494c286903905ee1bd430f8786a333493c814803b1fe646642a5901ea4cb194c2498400a4c3187c37a517787ba45da925c6370e761d9c3b08787056a46e61cb82eaa33301ac8cc843aa2ef196c8dc843a8a97016c2a5443b85fe494a05fd031017e3b7421d80bf1dba40c40fa902b2052492c7f981e103e6407c81291772303111c03751778cb6013c0c780070012009c79d80c51f2205ac05b812d22ee094417b91811179492e02683dd03c2407c32d82ff24a621c445588bf0806144c817844d247700b4037443b8cc210ec205522f805201ba242c04f090947761c68244a373241c2015181a45e07128a5d1cb077e0d9c139489da3723e42420c02700dd195e4938840817f02fc818462fa29602da05fd181017d183617f81c28c1700cc44e460789261b821ffc3410301039e299831b026102fe81583ff01ce183430381db03e2407c81480bf0002493c947902e890b411448391a2817f010c03591f31056209412888f7124e21bc8ee81c31f220bfc93080be87ff40ac073902507fe40a492580cf1e7603247c880750086189c303865700d6007c3f38fe5206618bc242903720721cec93a43ff81ce40ac81280c91f22033c79d83ff205e1e7c81c923b203e189c7098e1125061a0c94043ff80ea010c303924f00d620b432b88ab203e22fc1ff9039017202ec13881c70c16181c201850d24c7384c0538784a347063c8d1526182d63fca92dc0cf1e7603240e78f90a4af055c04f52478a1a1e1290fc0e1023d483e0ab8180886f198421b91f8a08705ac05c454b9f22032493240e781ce4a420b7c61d0031039e021816f2072039c80f91411fe6152c00d801f240e493c7f2902f02ae410c2848791206d195e0c7882b11ee21bc944454b82de40e402180e7203e45047f9818f0cae152c79d80c31f2205ac8bb88bd11ee21bc92981c105ee09448b5517787ba100c2869176a2830f7418491c924a6241e91788bc8a9705bc81c80430a9601aa242c18f0cae12122a5c657105a20944558927117e47741ff8f90890b0ffc45e88f710de494c0e082f7061209448b58ff281cf05bc81c81db032a010c7098e11204a03240678f911e7601d41ff88b9124e209429a801b003e3f949078019090a11d407385a102e6152a29ac04300d50ffe1ee91c91fe6073e0b591a682df073c0ed901f03e240a40b7902b0a6a496a0b7c1cf0cbe450431a872703e240a40ed901f00821a14483921f0002493c0b783ff205d487e020806a920f209c416882b125222ac47b8907117e21bc92391a0839f450481280cf1e76073c8158635006610b444ec48707e1073e8a087e7039e4a2a3f3c0cf1e76007c7f28487241d073e930819500860fdc0678f3b01923e448a086350cbe019c7098e110fce40bc035882d115622fc93181cf243e4a023f3c04300d6065402183dd0cbe384c41688ab117e22740e7826f04e240d432984030a1a469c3c281730fcd227641588f7113a0bdc92b45358cbe384c708801b240e18e4216840d07e214d429d9295890a11d42d0525b808201ac41588f710de496c020818f0cbe070c32a90350e4249be31c926ea52714d42d05141a2824a468c0902aa4d7019c0fb523b819e3cec0648f91252248ea1ffc3ff1fe548ee32d804124e609448f95141a282407c0209033251640940f89029247649ac817806b25230004947c3ff251a3fca1ffc65b00820bfc289811f240a210c48b83fea51b007c7f2920702ae006c82187ab8a121eac81b526ba066450480f80412516409491d924f00d548ee415923b11ee0bdc935528ba03e0104033827f0192033c0fb8f911e764a2c817928d0cb60f74020818f24e609440e08871115622fc201851322863fca946c65b07ba0bdc18d92531fe621c428988ab117e100a945c0cf1e76384c7089284a5130704943c25101754a1631c844300660fc41f9848508ea13d42d0852d0bf615b2907c02f0192483c7c8514183b6409406480cf1f22450479d528180ea065401983f107e60064242847509ba4a02941c06700ea0fdc32f86390d0a487c05d52818b4205cc05c514183be40a432f914124ff1cec93ec7a5206d45060ca8e1324fa073c3c18787078e09c48a0527d80ea071c05d527b88e6168293cc043208949de39f8372a29f07c481247cb8d921b343e5914ea4eb14241738766a4e701d405d51a38cb2468a938c68b0d9949be2168684a4db1a2c37a526b90de494a934c7190cba1bd2923c65b031e070412883dd248d499e17b8132a4cb076c8125263a08a40e433183dd06423fcc28984030ca6) (q (ReplayFast.packedGroup 6 0x20ac47b886f1c22407c0c78651241a07048fd903905ee19ac818903504b23e4402e8f8e9c2344cc30649298e0619da306c0852052384405f90251dba1834020803f007a407c7f98f9104c60c82306c0010cd6183448cc001017e409476e808500d6007c9038fe5085614047e4840d090e48a4488460d80023b74306803b00822462306c001105623dc437860d00c2227481c91a3123310ac80f88b98cde103244ec66b08561eaa0e1c18f0385183641588f710de00040428ff304d2407c031866f1f1d09a60c786510c1900060428269000214cc91640019fe63b7481580431232021432783dd04d2143420188bd11ee21bc899901f031e070412880850c9e0f7476e8043080622e4493882500d6006c0009207240a24a40af80ab1139452e1cb8372a26702fc0ec902484d309a418bc317207140ce0ec901e84d32464134831b20622464073831b24c5384e0c7926504b2490a134c0bf204a40ac48c81d9203e3fcc70989191dba010c042806b003e09a2709c18f1dba010c042864f105623dc43791fb03820bdc818878504a2384c81a82591f22029c05e5031a46e0212190c05f032a0c848d94e118f3a40e2494c0bf204a02140069229244e244248cc0850f5e40a205fc0bf11cf1eb404248bb803e01aa443c513080502fe05f902e90cf063c911483d80c2103240bc061081114ee28c858311ce249447843178f2a0212137c6510a9509a67f2922b0e76190c93a40bf84fe02143398201017e3fcc0fd8edd062e017c7098e110192033c7c88f3b02d645ac899826904de0dcc0ac83d5030103de0319124817f02fc21580bf08223b7401f827f010a19cc10081fb20560f74327853b2392100c81c850d0cda0c6491a40bf9dba09fc0428673040207ec05f82f701ee00fc04283dd0c9e107429d91c9080640e4286866d24691f9e280856a8a77021420e864f117a22e447b8927121e209403587e7206618a43868676817f02fc07bd139205502fe042841d16420cfc0e38b33050e2be2042d031010a198405f841101ee14b476e44378a764a4a07cc061086d03de81880f703e203e481247ab80c2150420640f9810a03e402e921c8d0f012c8f740f7810a40c433080bf082203dc296c05708150716208840a81ef03dc31c903081ef40a476e808501f201847f980f7203e0bfc02e8f910082063c8188661017e104434281f70dfa1c8439390352066195412c8689038621c443688ab122e246442186e1080e1434056812081f3021405f841122ba40c207bd031010a198405f841100c6102a042d031010a3b740fa902b01ee021476e8055203e196c0288f9100a63fcc01d83dd206240a421d8871115622fc0e2902f01f2197432f90352072124c28b8404838b03dc02a901f00a63fcc002902b017e10448188639038a0fca07cc52d01f24092303c3cb030114b60428edd03e640c207cd02924a240c407c863724f903e607b80851dba00ec81580531fe6015480f843b10ce249c4438871115624640288f9104a6196c0088005001a02fc20890310d0a49fc37e8e131c2218943438607206a1b8c3488781079a14b42938295018a16841098f3b02b60272042d02b017e106c81780f720620ffc7f2914b22a6077c812901f010a40e48a780f8810b03dc01d80bf2056106c8179031082218e48a59153204a077c80f800507e613d427383f10b82021407cd1991fe5021632d818f07ba384c708808524a6070417b8255206a033c79d84750b4214b43d5408587fe3f94070924f1c2638444348929102e20f400180f9010a22ea8a5c0f7205602fc208841b205e482481b87a5205103de81580bf206203dc8a5902f083607d476e514ba296454e0f89030a29740c40fa914aa29f010c070914ea2973b74812925b2062077c80f83ff1fca010c7098e111fe603848a5914f8612145c8f692528f571f743c240f7a05603dc3d550f1882201ba3d5c0bf082240bc20d914e838b196c027851323de1eac7f240f7a06249ac07b81f31db903de815926b038a407c32d804f20520f7405f8411206218e407b8f9121e21a1432e865f206a40e424991a310e222ac45f84050a1a454c910c4ff0ad543c632d804f031e1bf43908727206a40cc12c84930d1207043708871115624621ffc639250103de81581c5203e03dc7f99031017e18e420883ff0cbe40e40b5915309fe43c41f95153a44240a21ffd02b038a407c07b8ff3206202fc31c926b08221a1414f916881ef40c405f86392052493c32d804f031e0f74208843b10d224a440b883d07fe0fcc92680331fca3cec8f780e10a1a145c0019039010a197c925915301ed4a160b5812ea4d702fc20881c524d6453e91d8edc838b40c40ed81c52062453c7c880c920494a06280924c913f24dc44f8352a4431e4c81b514f83c23b720e2d0252062078481880bf08223b7431c81c487ff139c28084ff1fca40dc0709220838b384c70880cf25023cea05fd031017e07141ff805d1f22015c76e80c9229d49be30a868487ff018c02e8f9100ae3b74030803b000a00341ff52498cc2101a1ffd01f20523fcc064902507fe195481a87210cc249ba1ffc2ff019240940c786610386030c4338f3b124e2094035801f1fca18e421681570d0a0a9404e41c5817e40c40e281f5206202fc1ff8edd038a453c8ccc0592439152e0c7924887ff) (ReplayFast.packedGroup 6 0x774828804f088242bc38b9141249619da93ad0b503da42e43d981e9210d492e7f1890b22e6496c2868402a27700b493e8044a207055c0c14045808a427c02b928b1efa009c93a4045a03a492c7f1928b1efa42d494692810a260114013928720e6094c32d9103217244ec9479299a15e4a5e31c9032a207196c20c910308054a369468fe3250e0334839524ba5163df480e90b5252e492c940d05103ba0784940524b8822492c217909ea497012c03a80510a26196c20188bf10e2492a94bd28b1efa4a4e0288840a51f144c2098402a5174a2c7f1928f12214a46015806ea51f4a1c83980d3251b1104857528ba50e03148395289a13e015c8ae528783de07cc84392838f5e42e2940d0b924ff1ecc843527d80a649d293dc6872039218e41f8862a4f3004c0865275885e01ba269c47d09a549ae839926784ce49ca932c827104a217c37c81a722e207040e1837f058e08141d5882f112a0c32931c0411175496e37c924f22b6004c93352538cb6013c0c783dd0df245cc927915b080601c408b8002a4a3196c0278255091a450a927c65b009e493637c924ba50e0702921c271246f19a489b523589c61d0c077482b809a20aa90dc68f243548b61db83daa4570ad41755229857a136a913c20f0c491b8612b86e0a44714241fa521d8d26486e03b8210a40f155c5bd517b8be213048bd52058bd21812901c3c306e547ee0a591f98be2060a8f9c5bd0f9947c6333840e84d3012c1345141808e45028f7c115103147b61818515165147ae28083f2a3cf18e41f8501f805a407a8f2c2ff120d476615b80ee8b1f163c30251d78cbe4a0a8e6c85b0b0547262848904a36717bc0bb51a18bce18128ccc45b010111d603c84751f49460e2ab8b4aa2ef193c200426f808e09ba8b5c6510381241e891890722b5450e8819122a28345fc32d913b84a6440e45f90ef90e207023e5c63d0f954386332921aa18b01048f950bf83264732823c38521893fce0178ff29c27194c709503f8836480a49bc04f22ed24be02c916a924f01648a14925832a44ea48fc7c3217d24761c390e0923701042a54909809e4502480c3dd239110ee027843a8a0b063428248ff8f7a411a3e9c7d3200d23de252903e91eb18e48c148f3a24e44ba0a8c13b02a1058609e816082cf04f40b347c98f6e1f220d1c18d034506860c681a0834f06340d341538276054a0aac13b02a9053609d814c829f04ec0a748f1866243ba0b4c13d02d1059609e816482c704f40b141bd831e06f2201c3dd080507060c781c0837f063c0df47db8f721f6a45bc297220510161ee8404913322dc44c485b916e216a427c8b7109d20ee45b883a91ab240447f48cb92022352455c901119520b6455882c903723dc40d48bd91ee22f2409c91b1025232648d88c89183246c4604837923620da477c92511dd223e492888e914724bc451482f925e20ba462c92f11891ce649b8738914b24dc4524073926e01ca449c9371125000e49380028e73247439c48ef923e1ce2307c9090c1d160e47a858291db23c42c148a791e6160a452c8ed0b05228e477858286a7229c1a948a191460d4a418c8a506a520be450835280e720bc0394813906201ca001c8130005206e40d8002a2ff196c027848f080145e63338406a2c30124932515b809e494a8a9c41b24f144ce0c991d889b71f0426d41a58c620692891c04f234140e62f391e49fef1ef47fb500f8bc2403a81bc06122c140d6030915a81df051c07747478f821d1a108c19704211f863df87e08fcb1efc3f2415d828605720dac19303691a5e3e186968fa31ef43e847cf8f7a1f3a3e6c7bd0f990b060cc82c082ef05140bb47d58f7a1f523d5c66b0f5540461e19010814f1efc053406380c6448a819c47d07e140c609581c7017940be26c8542a057014c91d50298a8219ac127c31b22cd09261248359049d4096025818f243e47ac8f8501f80ae01ba7f9c157020e004c04e4fe588723e4602b8f8f8cce102a195c4390a5e0caa76ec15f0311182e31f860a909b21341a98901114d24660b580b690e322ac438491788b61222042c30f06e5000604287ad000240ba488c02d1087014403744fb800e02ea000c08524564854000440d8cca1a2c312431780a645e205fc4fb0ced000676e80850002104420e8425205640bc05f803b008200fc80f8ff30cde47e205fcedd010a0004212902f083a40ac20880bf0a0200dc1f986110c8640dc203852f0f1e40e205fcedd010a0004212902f083a40ac20880bf0a620184206866b207248843c79036817f3b747f28919010a0004212902f083a40ac20880bf204a3fcc07089110a1a14bc81c8317023e210c48b886d23f644e480f4911810a3b740008425205e107481584111f1e01749048f91206e18ac4884f8f810a3b74000841d205610442044f3b8cd6479a488c911018618fc3058f3a907b14c441e4e118a62205a48cd0291dba00042088085083a40ac2128919205d236e49788da923302143d4879d206e40e4904852f0cd61032473c3f522fe49ea44ec19503f9221e42383ce80030004473902e90570f74443460d8cda0c648b340eb81d61392283c50723ad0c5e18490328003021418b80010a5e48b218bc0bf204a3b743068317008240ca18bc00110563fcc44e831690570c5c41580010cd62462415c001010a)))) (q (q (ReplayFast.packedGroup 6 0x42ec06880c3019e42bc7f190730e06098c48586e10f5a42d2131c479203a42ec27d90b90c961be4493916905ee098c0e1905088f304740228f19007a3df400e803f00d6011478c803d1efa11e406890ae88f3209437c8479207a011478c803f217613ec85c852b216a1ecc84381e303a641cc43390508a5747fc4878479207a1b8437e852a8dc3047485d84fb2172192c33b86270c5642f421e84ff0c1300e41f9452b8c0614aa23cc0451e32047401e8f7d217613ec85c864b0c5a11e4494452b887a134223cc03f003a480208ec03d1efa104427d90b9008a3c6421190af083a427c212811d2169073e003845c823b011478c8eb11d5a030c7f1805d0c06102423c84cb0a56149423785a0807b13ec85c80451e3200f42088423083a1094857909f216a00cc23e925722da0fbc31386110c8640f42738501206a42f40108ff1203a0b4407080fb81f6069a01ec0451e3200f427d90b9023a40f431692752176192c0228f1900d647fc4878928807b00ec01f803d203a073c7f1411da4ea011478c811d1fc600f4035811d1fc640dc84f90bb09f642e4325882523fe4a0c48a890f20e61c1c33b86090c4e1b8492b8491215d0476018819324ea40dc84f84fb2172011478c807500ba006406f91a702be449403588250df2195c91f850d024a047480e5125808a3c6401f8041203a41440929124a47f017405d840f04a219bc91f50e788fe439a941c0451e3200f427d90b92176209437c81d120a249fe12c916aa4eb40dc84f80451e32006c010801f207a3fc4323925724ea42ba93dd0bf013949d60228f19019603547f1907302ae08e48ea5257885240ca929c2e3020d40de0199036a47f45ac8285037808a3c6402190bb206e3f8c8b088bf105a01ac7f180451e3248fc926c0cb215d48fe27d90b9008a3c64010801f207a3fc4323847d20660fd421e923d8a1242d43d390bca06f01d40228f19206e008400f903d1fe2055c92b91d508fa08e4857904381aa41ca81bc075008a3c6402190bb09f642e4325923f215e11f491e9257216a3fc445d882522e640dc4159051203a016c821523f808a3c6402190bb09f642e4325848d247e100291ec43d0c0611f426540bf8c961c1424680be89f7011478c84fb20e6035406790af1efa472631c843f2065457e01b91c8a06700cc819514388d241ee46488a690cf19544334889808a3c6401081eb20791cae166914289f742ec0228f1909f63df40f881db210e414432a88890e56030c7f14fe580c24572395c411008a3c64395909f00ba41ec219850d215e108485a83ff01f249ec7f8472b8822011478c8417083642bc85a872b107d222685d81db20a219540f89087008a3c6427d8f7d003a22240618fe3247a1be40e0927d1fc910ce3308432a28718cc0d350378df245cc0e0882b1fcb09448b4901c9233116434b4889808a3c6402081db20a1218e02c924e81f7218c07d44fba176076c8288655008a3c6402081e7207a07c484384fb1112070493e825104b240747f1805924e522260228f19004221bc8ff806b082200cc94b429580660a5241fc60309a113ee85d80451e3242bc0f381f103b640f484390510042195427d8411082e108484f90b5006618e41ff83f301f23fc4273901d01c20b2c93e80fb107e21b227dd0bb03b6414432a80451e3201040f3903d004207c484390af01963f8c03a84fb00d6209437c927d203a21ae02c891889f7011478c8251218911361289142886710cc17a4295808a3c642088417253107862f8818a808b011414a81e1213e015c21c884083c30784843844d0c9e13ea226c1e1210e113427dc1f52171113614a8027008a0784843928720e649d4226800d00aa01448288fe304de21a437c885f12160b3c857844b03d240f423e83ef014214041098ff1004a1412226c295004e01bc2228044852b07848438045250e41cc7be8295203a07a40fa81dd207a42e4828821f00461944025850510ba1be42a58fe300a21134208843924a6427a226c1e1210e0774828928720e60a5480e804b03ea42e432881e9207a3df4011821f0a0a217437c854b1fc601440e08251065313ec03742cf8e2e105433b42959efa0784843928720e607a40fa81dd207a42e4828862d0ca24a0442e86f904de3f8c14a80d3215d0a56022844b249a40dc84f41e1a50e41cc14a90af03c2034c7be41e1808a4a0c226832f004e078482881ed22de407419482ff242a0ffc85e8ff105e20b3c5854295808a4a0c2268fe5250e41cc944905125164a6c94e86fd079a4a347f1805122be427c02781c110d6222414a92931efa087c93f528da50e41cc941928d21764a24828928b008a11347f280470a9621bc06288bd1efa21042b680570a1a427c2498404a53b4a2c0229283089a1342946d28b008a4a0c226928ca5370114226928720e6095485d928d8e3e1342945c60300894a260f09282817f02fc2004fe5808a4a2485c864b0c9e42ec7f2909ea5134a240f09050a5130114226865b25114a06011821f22e149fe0f6903ca49b013c029928720e601bc003801b0056009c81e8f7d043e45c4926885ca4fb012c17f81c2a4eb011431592152179492e2c28546a2831844205513b90be243433b4045805a42d4022913b213e49d48a090b900a646028a0d03d005a49fc31684190c9e014c943907300de) (ReplayFast.packedGroup 6 0x8940c88889007a134c0908f8f213e046c00180a9008a3c647558eaf02ea40740c79073019e07140ef905100d606341ee8827104a217c37c917322e2456c2008403043a08541838305022e20c440c84571025071626980451e32064480e818f20e6033c7be8075033600f40fb805b0389063e01e84d302423e3c84f800303b607c40c79051210e209437c843a82eb20a40c88889007a134c0908f8f213e046c00180a90daa3aac7578059031e209c412885f0df245c40d3802f06fe41cc0ed81f124ce41448438f7d22b60704162821905fa4a0a017c03d09a604847c7909f031e209437c894b052a3fc402c8003008a3c647588ead019e3df403a80c102ea00bc31c84750cad20a614a8ff103220484319915f2179063e1128889031d0a5614a803d09a604847c7909f00060894444811b0cba011478c806b104a1be44a583398dea184c3424295807a000c14a908703e241cc0228f190e3e03548574295844a06440cd8889007a134c0908f8f213e046c00180451e320b2c0358827104a20a442f86f9113644940d3894b0426189c14a83cb06720f3415590728673000c01e8721079a41ca14ac32f0cba0ce417b862f0d0a1c840fb4225807a134c0908f8f213e000c0228f190836105c85a90af0e3e20fa0c8c03d09a604847c7909f0006011478c903d03ce41cc0c88295019e3df20c8c003207a07ac84380451e3200f426981211f1e427c0eb90510cb6222408d8225218a209412886f922e60642444c03d09a604847c7909f0006011478c801b0042007c00e8889207a3fc47be90870326075c1ff8075052a414485a8937203a016486a46578a0e0fca090c4110236011478c812100d6000c21f90af008a3c64010903d03ce410a090c003085a427c41286f9129645cc21f90af088642d4208811b09a6195c84381df20a2196c8ad928f0241252e08d84d3007a094413890510e57196c0e046578006110c3d890b484c71d9c3b082b52295064621d915b0243100c090901c831f046c112412185ee1434282411b807a000c26980451e32010c84f842d1f1d000e269803d008a3c64001803b007e0104021901d20a2427c334827100c640c420740038006427c01e84d31f1e10a493590ae80e303941604003808a3c64001801b003e00747f88f7d024240f432390b900e20b8c91f8501247901c6090903d0c8e42e484387a924c1000e0228f192172107432783dd024240f4269803d044a209c41286f922e6195c2018263105642d4001916b20a2016c13881d30c5e421c17b87a9217a134c038815f023501c64a580c1157e01c48f74003808a3c6485c841d044a20948b9864f04c620ac85a86f9080614341ee84d3007a09440c882f7022e18bc828818f0876000c8438071017a048481e803d09a6094485c8eb11d5a05c439581a905b60b7c824c47906e51cae1a1817d0ad21e8427f90bc8c5f016c9214191824240f40228f1921721074112882522e6193c131882b216a1be420184010cae209c1ee84d3007a1b548ad905100b6074c84387a9217a064408dd24102363fc406f850322ad064612880a902be403c08a83b10182215c0388881103206441304263a172193c0228f19083a089441291730806143437c84d3203a098c828915b22d60bdc128850582d60164317426389a600f4138916909a50896022806b1e31048685c84d3015200f436a80451e323aac757819b0042048484f8043083a089402d905103f609fc035862d0042209c412885f0df214140d3916b06fe08149434225808a3c6485c8121213e107401092891efa033c131905110ca0892131c0451e32107406790730042134c01e866904e207648438069008a3c643168021104e217c0d3872b20920b0c85e82631fe14a26022819b09a64a2401e41218336134c01e804500ba04847be928980ea499c0fd81c584e202ea090c0451e32033c01e866709a601740e280451e320084090886590ca47fc0344121807a134c839866700ba07140228f19004208948288121105201a6034806a8243134c01e805d24860bdc1338667081e14340228f19206202f48f4901d02be00fc0904225a172011478c80210a0a086411282130c5a069c01e84d320e6099c0cd80a90daa3aac75781b70ca207f494386f9121619dc37e83d905554a1e328804122d6070c15783ab2507097c4408830a4d7134c02e803d008a3c6406880d524d63df2940c3c90bde1f92926c5e70fc93e3e02e8f8e826f05ac09b51eb8c8e10f48194fe38c3e1d9a269cfe323d63df492690b5007a011478c80c90196134c8395275913e21cc115524da3d63df47f180451e321eb485c91c92499498685e82e90a1248fe0da83f50136042a900c61b24c147ae7f1804501863c62892c2cb0341134e85786030e4610f426946098c8e182285dc71f0ed140de1b990358e7e0b027d2cb69094a2e02494c8e50a31245601983ee8e0710ac8f546e18c5a4a02295c64700720fd227dc0791f4911e6349821084c747fc487803d008a3c6420e864f0cee1ecc37e90b50dea140c08ec61f0c261d9a01ec52b007a3df40228f1900d2011478c803d1efa04740618fe3121642ec27d90b908f240f4325826320e5192e316864b0e0e44ec940452ba176047427d90b908f240f4316864b125111e601e8f7d008a3c6403480451e3200f47be84fb2172)) (q (ReplayFast.packedGroup 6 0xcac726878f1ca1110e0d28e410e2638e20d2c1470292069400c84491c7a0d6c1b68193048a06940c686351b26064c706835b02860da41ff84431bc20fcc27f8e4d05e60b444c38087139d11266c981a502de0634224843f1c72111c230c0d11ab1112631a84490e4a1a12224c19306b60db412286351b261a1471c854f028616541b1858d0e32181489f85f7133a2774547808d0fd6296c35d8a8a82df051c0a4816e88671864368442d8c6a1c942248684834b06346c9836d06b600e40168037048a35640d2842d0866110c1ad858d0e4a11ec4eb87d10d9d10b66f08d5906da0d8c0a481450c92197433186610cbe392470c82751c6a3944020914f1bee10b428691f705ee456c43788bd080a124c353442d828e051409741a5805a356400d8e3d034a198c330865f1c3238d47288511005d06960168d5908661c943b4418d885a244c7228d93243e00e40168d59003606340d2843381a238e20d2ce411c1a356421e81a5086638d420e886488670bd492241a59c8235640d2841d1c6a19bc0fd41a59c1a21946ac418d807238347228d93034a217437c80371bc200b46ac800b06b60db4125814508c210cc0c68e350cc6197c70c8e5122b6453c17b91f71bed11862218d931c8a38341138de106b60db4125859f0b1a0da42448e390fb2118427f8e4d05e60b44616418d888618e47068e45034a21741138631031a37841ad858d06d210cc71a86530e3e275c3ea8e4d05e60b443e38c308ca70f74722859f0b2a16342cd891f1c92189434486530e6d10ce21992458186370a90fc02d1ab238f492284110836109490f5245805a356401c8e0d0036219643281a4a43f39048ae8e34a1772e4c0448c429c57382c7404dbd81a63592489c42d122600b46de9109018a352a705c143028a36fe30181829b7b00b46a449d78c6e1a124d6c0cf01aa368a489c0cf2549205632e90ba8e6f1cdc40a4861807e487a216c1470292462c489842d06b60db4125814706c6052400c819504ea26b44eb92a71b7a21846d74dbd843e088c70a49d793ae095c1298e2a93af167c2ca858d0b3636fc12a8dd8935b05240a280c0922710b41ad836d0496051c1b18149028a39146c98e491c1a089c00c819504ea386495382590d4f03046e1442d86b60db41258147029205143538e451b26244c70682270032065430e89ad1c3210b40d28e3510ba196c02786f90382094406089d70162370a489c1470292462a430cd8d1b0236241298221254d1a9e922814702921a9c11082231b12064c00c46a786b60db412592a90b3e051c0a1858d0292462c00c89d713061a9c956848913aa12a40448da28d4f0d6c1b6824b0292051c00c8617248a4aa42cf83630b1a0fc424489130d4e3634884929910c23602489c149028e462c70591090292051c00c918b06c64a646de886184a64a9a353c149028e006430b83f108be188430e83630c620694430891322124a6437a86fd098e1a9c40089dca48b4aa42cf81470b1a05246d78e290032064c30b861d1c2a087c2168e7325560fc4244924510d2217c3708e990e3e1a12955c1931b5e0d6c1b6824b0b3e163495589d509124ab621f844103f54aae0a18089130510b6205842f085a07ea922c149028a196c027854b038249146eb52a9828e05240ca8018a54f051c0a489cd00314a960a48145019202e46c048ff8b860e5c47f52a3811a054a950c6ab0d6e189294fc4a50b4e02340a98191251d4a760e586709163225c458529b8f861a442d05299832e06541395297824a04a400c52938a92153426c856e85d30ba491e528f8b4e11a2946c6b50d521892945c7550eb61892944c61b0c221d9a481c5ab24e120ee41d8902a50f025c0ae5261853e4982938c385010e054a935c71b24e149860e38276a4871a3422e5241873a1f4291fc4fb0b413df62e58f7ca3df0de414091eea47b19140da427b8bd61f9213bc27b06c209da8f7c2050455465634c9118a2af135c452514b8dd64352892c5e721ab0f1c89f50bd9192215a85cc2af02d142d62de9118a15f1384077509f8722446245cc7ab11720c92843c88f05a941ce2f59002838b097c0e2849a9fc718f47f186cca0a31d0427240718e8601c2821c0b102d140f6818825e9a171ee43db8d0aa0632164441501d86a20b5280ac87b04bd3fe6102828504553fc635285b30f913df61ce91189e330d4410a82d488d3114c2344ee38c7a49c276cc81b0c1d3b5e3ba877b1d631ae435686249d5f19cc3974eab8b7a0e6c2f383c322321f9489f86b1104d20c61cd883092971644244489b8c7e0fca411c82311c122262cb8488910b16f43e84169875a177408c877102d20c3441fc89710a920c62de857c905302f47d848278cca3fd240cc84f11c1204e26c85448caf114c24d457d8d7a4462296c2e70da5134e8a2849a887719943c043078cd6101a17ec361048d0b262be8468858b2374275429589ee1682112c2af113d0876164822c84330644232415581ea05520e2c88511ad0646464884a831f19ac296417588ba1682090c1c704e5046e40f8496822f022c055828302ce4054022c83710ad00f601e8045009e013476b4045807a3b8c0258ed8807b00fc02080431ff100be020841b0cb601ac8ca8402800700f4269800302423e3c84f80450cb641440ed81df20e600bc0e240459052) (q (ReplayFast.packedGroup 6 0x1c9c31a86cc8273051c0a48621003103ee33286f481c300a4084403b82de3a04226816f1d0200ec2208d71087a3a3c0708e150292051c8c5801d085239cc021843f1d32193c208806b104a45cc4158e0300b22192070c16f1d0200ec2208d71003a03846f5803702de3a0401d84411ae2007421f8e99087a3a3c07d87a71d4d03ee0708deb028e050c284810881c305bc740803b088235c421f8e990c5a10a473980430c9e10f474784111a8e04e445d88250f4e1ecc3cd91731d4e397c756868910561434932860d1c5100ee0b78e8110e2001401d81f31bae017402880591ce635c4701841d08363a6474791c90c720ffc9048daf07e637ac7538369003a139c0708e150c660b4407d436987fe47241b6835b06d2079c0f5824b05de44ca0f9c03b10e205bc74089e11b5e06340618d7100ae382c0f98e731d1e106474c444d93c236ba01dc8710076016c2268dd6807700ec6b8887102de3a04714844d1bae017402c89e11ce6380c6d7801d0ed2353a226c03b089a35c201dc14510e200ec0b78e810b2a166c028805500ae014c7058dd71c5239cc7018e8f0a8a196c289882b17f222fc05590ee948f05140a1920a90e321c46b88d4b00dd1136523844c9a9f3a3c0b78e2a9a9700b46b8887190e2291e0b78e8113c300cc23e91a893730db41ad81430292027c0518031048d21c66d7910910cb030c6eb444d818636ba0b7c147029227846d7844d1bae00cc6a7816f1ce6123c6a9886510e2006452381f31a9521c66a78d5310e207cc74c48719a9e014c70180551c52354c2268dd702de39cc247841523ca07bc72f48659a9e21c4036886490e310442268dd702de39cc24780491a9e111c74c864f080222fc4388145032a26e471480ab0381354e4f08daf1aa60db41ad8d5882df27846d780331a9e10bc02b816f0815353e2268d4e9ac3009c04f444d9aca442402d8e291ac239140a2844d1ad3099c05e444d9ce6196c027910900a235c420b81451d46123422680bc9acb27846d78d611c8a35540a4814500ba0a5c05b4d619aa627846d7836d06b609fc6acc2471aab050c0a480330139354e0a38149231627846d78d531bae35540668e449aab00c40a181491aa9354e4f08daf0062050c0a48d531c8a355611c809c9aa7014406a8d709a9f375c0658d7093c327840688d7093c3031c4f08dd69a97105474c4d498bc6059a5f1c6290ced27860289108935b16541b1913e926f22bc1e74921879e247e43b88b29227244c48f80c3018e359248fcd490196368a489cd4b1b0203446e64653828619360a281808a23050c0a28182831b0634288864d018a03246a4464d8a22063406080050ca635246c089ad00ba016c02c8d9f1b1a361c3268d991c16369c20d89368c9b050c0a2864d0ed236fc6d347698a2600ba326c1470286007c32692531b05194e288818d018200ec0a1814501a6033c6b28d4b00ba016c02c8d611aaa353c32d81830c0635a42898769117e21c432947699aaa196c1b68363028a100c2088419017a35b413a86390e3e19743424653828a070412880bc8a230634060805300ae014432987691c1614446cf80c51b911da63b48d8101a637323b4c0c5019a368a329cd87018a36e2288c18d018201443298143028a06041b1835b0a260f6c06080530b2a166c02b85450a21194e6d380c51ba114461b180c100a20db402a8273031a0d6c580828312422ba20c6c0c106da16541b1859b028a364c0c68dc30186031c6ac8e3900a6015402b8e0b1bee09cc71a8e3d0a8a144c0d2c1a517c602bc60141a581562c020c6c05100ba01646ac80d11c7237dc71a81430b2a166c0a281830a2238f42a28513207e2acc26186528183063406081a5089318fc016844108911b86370862d2275069688481a48c9710bc7c741a58c9606940698768921b1a2c9344865828e052401680188ed3192c0d280cd1b01192e6d181a5018a44246e640c1834a030432589ad1ac91c4e0eb82448c97192c6a480d30349192e0d280c1135906160a1814503090306060864b1ada06940678daa8c970db40a4814706b61c4c12281930c951c4e0c687250c6a11ec36686190ed11936010801d1b110ba601a82e88c9706ac00c40c1831a0db40a3835b02920304325918b048a1a9a325c1a50c9a192c0608411034a108c20e8e691f1e03246e640c1818206944d6864d9b7a3522060c64b08220694389841d019e367c060864c8e27192c20881a5031a35240628d4b0182358420c8d690c7e11ec1f684ff0f4235e2060c36d06c605240a280c122a20bd2353c63f0d4d192e389864a8e6f187c3684713a2120694326c0c9019e3602325c7ad1ad235240d2818d06da051c1ad8149231609146a9821f0c5a1b84325885f1aea243434587130dfa19dc326864f0ca21e843d78d7d1ac235546bc8d5d0a5e1832389c63f028e0524366847b1aca1c5c62289e107ce0062353c47b24d501a600e80688d13010c20144438d16466a0d2c443034a1eb4720465381122d62221c443005a38f46c98d590a23050c0a280d11b7e38e2221ce3d0886382c71e44618c7e10f4224c47b07e1110e0d28e411b26051c0a48e390032064c0ca86171c1a3864011862d0ca2110c2248677121a217c0d38511231e1182288c50109fe37841688e4c8893185c2088423082a0fcc6ac8e3509fe) (ReplayFast.packedGroup 6 0x4c9699283d1264a4d041dd836106be0e4c0d490e8a6830f4c99250d58bd64352663c76d198d4cfe1a083daa64b4c6c9928b3ca307014c8c1532586824c9299ec9330f9121c64388244a64b4c6c59e932507260f6a99dc11926731dc47c65337815e2f0a764cec91e3a03447d34ebb9d923aec0638eec8fd3197c3f45335907236e2492c7ff124902061b9859d01014cce0578b66a66336e486080d6a65f2e0c996c7ff17014cae76987c71da14ca639080a6a64f4c6c59e5325a6360a8c1528cf526471ffc5c153218daa44fa881c053026543a6175910321d14c7e7a78eef01863ea28dac20103f201548da523780aa48da953c3c7254d3a0635c8e80a63b0254122531b90062e0a98cc0af1a514c5e0958326a60b026c98241058b8a0412974c80325d1016e2f783c900b54c563be87e8a6271b6481e53119b2649c4625530f8e621a0c265530d872e4b92605cbdd1ba2302a985c08302994c263558918a60f1dac36a87daa60b06a41528248a6071bbc6f952a78dde1bb495353018d42347297fc69904553fc664f8c61040a21ec2bf8c15014e1b547f852fd8d7e092297dc4b31a514be625992f4a5ef12a469352f5a2a24bce05690eaa5e3375c48fc91f23dd4a8e35e8f7c8aff433405592a30afe059a977c0ad1b7d4bb692f8d929a630f1c37782750cda44ca02fcc5f1ba234c202dc05b00be44ca975c80d1a854ba64068d40a5cf12cc06c52e58d763fda971c6bf048d4b861bd8d929fe3327c6308d29040a3fc296fc3a722a14b7625b8466a5b720dc45983cea5b3066c17852d78b0a252a96ac35f05d54b4e3e1820b06e54a8e09e90cd10f64a8c44f52afa396352290fc5e3243d24964928c9ca53f026c94f5287972202ac5cf50eba1d6215a86fc82110f141f620e907c8dbb0fe424b46a38406091a245c3b102cd0ace0a382b721bd0ac605a92ae820304049434073815e0eac1028283070e1edc09d85b7010e411c7538845109621ec44f883710ee096c12f82b10566035c11582290caa06e436e848b0d4600840398ed8a5a302ac1d8903ea59f47bc966c87710954b2e0548d86a5932e9c6c98cc2a36346b400291b0a58f415c3e39058a58b12a406c523f82b6026c91f52c38ec20bba960c0bb1b0d4afe43d8844a57b03f40808018a577232423451bd872a46f285fc5b30d4a42fa95cc68b048d24960558c1280b70c84492805b1b0d017e317892500be05da95bc0af1a4d4ad610292a51a4d4ace1b3835906da489a958cb7902322b42957c0b300314ab662880ad17b94aae15c8746a5532a1c312469f8d3e312a953c39321be43e415c8624a54b403c1d8903ca02b405442252a384b60c140b0529f8b920572947c8391d4d43be3bd90eea50b072405a8276830f029c0c3527f88b2116c108527b8b1a167c6aa8488a44f43e49138372a4d733140568beea4cb0f943125263850e0a346135253998a02bc6395241874a4902922c1a903f549061d18c72a4470ae41b9521f8156059a905c11902c12f2e5e58d931a29479630a86110f0d44ee1c9913aa397472c64780ad17c906ce0d98248a39702ac0578c04a393433c1e751b380660fd28d4c0130265465e3a0862489031204267518380a2361a8b5c07b0421454605685e102cd44ee12382db85b60dca899c5ef07921fa2082c10502b944263778624a1df1dd431250bf811611a625484689d471a9475150b58116036281fc5dd02cd40761cc809b0495400637689189b7b0a940d48dbd05d53fc6057825e9e330464756c5dd02c93a9e2db92709d47022c1154e998942019c06e48ab915621e2747c25f10f622b2740c393053606cc739c207048d1b9637286e90c49045e1d881169cd300e493d4e138b8e384a05fc415017d2f8e3288be29cbf0e1494f4535883614d2728c37f1e310b3e32782ce9b9300dc85f4d6585363722319c6331ac93936252928e9c9310949314e4580b24a1271ec04124fd1eee2af91828a97011c2a547398f761ce2477c7bb11dd01ce0a080729c1b0a5c7064e35870a380a6dcc3891b711cae027872a9c570e1c7f84703806e1c0a480c04d1201090e32082429af30b746bc4d718c8635c2714c391216938662e592409c2b00e4899440d877a400c20687e49c271ef423d846f232e4462706c3c70dde072c8834e0ba03a08a2701c5b52545221e2da88872545040e081815c9bef071c8e54deb8bce0f0c3f24de18b76131c3024dd786f20a341e74dd18b6249c26c9c5b51b2537366e486250f820ae486f4dc983961ba48834dc38dd6029a6d3cda91b4e168206dd00102c901160b3804501b536fe148904682430efc0904dbd86ce0d5c0d482469b7316dc0a94daf877a2cca6d5c4bd01b1368e01b85071135367e3638ff69b3317c40c44d938112054a6c6c3c70dd61f8a6c4c5e10fca1f841d086d509a6059a6c3c3c92365360e1a883a3079e0be412d42438062090c0da448388e6120c2d04d7d82e20f1c05e4d7981ca40d26bac04122d535c601b92228b37051c0a4859a9adb199c3784d6585a2069a6a9c2a9030102fe02780be9a9f00142054d4b83c60bba6a3c47b0d912fe63b9862493c3013c709444188820632438c6bf013d219602d91a68b37064c0188018889b063401d84418066121c8d4443f800a44221b4c42904cb11ec8b641f38e3a19a4132926c82df))))) (q (q (q (ReplayFast.packedGroup 6 0x45328c1d18300dd04062e483950201478e0bc8b3c9a8b35143fb8cf6a39f2e0c89a914d02f246f659e87f11709453602f8341031144d602f83410315432e27085a09db31d748de4c0b811636aa02fc05f072a050c60587bf2196172c7be8ed90792029c87c868b104d42f685e8468a1974c6c89a4c3d85d619141774c0b970a432c3fb8c0b187a33963f98cf4987b302c7cb805f0376320461e8205072a4b9466eccdd222a339289acc0b1679432e5c290cb170544561d980af0dbe177c25484530389432e60587f1167940561c3822b23c61f220ddd2630376320276cc1891817017c0bc8ad100be0e540bc8c0b077a472c7cb83db1db209fc80a8b0293bb33344ee8cc4a02b405457550b5840a277281ec4a921693ff60558ffca02b08145c089dd16cd3ff6989921e9db3017c1ca93651815350e49e87da80ab07e41008055226d34d693f83729817017c6058b02984f1b5481e4c0b9f2e05e457582831f2e2bac5c28ad1040a02ac5b386df25492ede62a8b8280bf017c55a425d87b60eec0c141bb850e0a0c61e405f84ba06ec1cb805f11fe1f3c3e886990b8e2eda12ecf97184e097464e808703760e5c02f88ff0f9e1f4464b86990b8e3744646884b097a2324233425d83760e5c02f88ff0f9e4b9434c825d176f2edc1c28087050608146058c17a59a08aa12ec05f03760e5c3e885a30f9e1a6497288ff1f2e309c64680871816212c4648469191d06ee55a825d031506e60dd81b91db10976581838b0276017c7cb8d3518c24d341c28283040a350c1568c1704ba318410282830756227c3dc8ff11a89305e1c2884510e6053460b82289a870e1417682ef033603c46a14d3596060e2c02f8389176e021c14182051d4e212c43b822903360bb415a8d349e8308141144d43a6be053269ac13b0f6e0e245db8087040a3a9c422884b10ee08a40cd82ed055a227c631c3ab1655305e07892d88e0300cc8ea42638bda05da0dbcf97187a1fdc631405f83163e5c1c581b70f7a1d543ad805f077a060c28880a7250217bc87c866504c62e6c206928b1fee1b8c0518bbb099e473c5e8426380be06dc0c180a72502199436a838b077a0f6c13f87bd0a2243e42f7875b0eaa1d747cb8c171a6a2bac102870110f62d9c05780fb04be1a4c1d58263165534d60c180a7250219943de838b077a144487c86e32515305e3ad87550eba0e2c7cb8c27192e103494580870b6237446478ff70dc6212c6468c9d11921a84234405f80be2ad248ec2b5262d017e0db805f07761d741c58f9716064ccc57582f9040a0a0c5b88b85170237441d986d9202906de55a8f97160634d49b08bb7010e06dc6a0931925f6447c69484b30db6432c6df425d856a333a0dbc1831606305c69a8bb7010e0e141028f9726c205141c583bb0f7e3a9c422884b014e4a0443d88770daa1cec332891d0452066c95b933104be097403383ab036e07f46668637056a4aa434983729a6b0e2c9b28c179ffa0aa460b4c558fd62e12628c5ed025605da60bc183077644d25dbcf9715d52e461d583b319a1277636d92a48e0321cc4228385010e302c11586991fed15fe1d890cd10f6059c12f85cf2641035e254904680bf277462a875d07163e5c9ad80d7268615fc055820505060e14043805f1a8634d42d88dd1208e2114425887b10ee097c380822a80bf487c42988390fe6017a2bfcbd505f71fcc5e840d7a5ca035c17cc2a907b5035e9ad820505060be45ea8b91250e2eec90f808b10ae20dc44080d901ae096c25b8067036e0aa40ff8683176d0be61db80a326b60814141813b070a021c62882fb1816211443d825b0afe305c5f787b905f2227a2bfd0cd0afe487c6684c0b870a37445e542fb82764d6c0558c1717de302c3dc876f108a227c15482f905f63d047ac83211e6531564ee875d07162e7c64b80871ba2212c41b8c55077a0f6c13f9115193a472c9738c8ea22b4b948e58c8f258a323262acb9f1ba221148668be519420ed49574c5187a63d224eec75b0eaa1d743de838b1f2e2e6c4ee8bdd184e315405583b10b624d8c62f93610fe6318c1de914d02ce214c42b88551072220488a93110b2a17ac62c8c510a3a1b6c9528c350406098a988c3bd227e103436a8ff704be0d1c988451d8ee2135c2a981190a394d8e7cb8b9b07164d8c9b2c2a926b94d8e7cb838b25ca312c3ae8c550b62309c5ee83b118c6487c4298839264e03c415483db06be14ac17552fb90664bec06c536185160a0c62f535fa59a08a299ec84f26794d761de83daa6b70ec41d98c16a6af18f431b872ca69b31840438bd2a6131b8c98452eb81a23b2a7cbcf9726ae172c0a190e90f7a0e4c9ae86b125d606241e490f9104d4bae9a6935b0fee4baa9a6d0e926b633d47cb8a3526ae172c1c9818926ba1ac49a6535d9f2e3df49ab47e98cba1fa29adcf9725464d5a9acc4a9015e03629abd0e903154d563b8935389ae036e2ee80daa6a3081c14b8246a69f0eb4022534da69a209e9408827014d4d363f98cf8a1d30e4c151834107b606a41a082a307260d7c1b083bb21d10bf635e82fd07b54d2e173815ca63b0ee414c83da83630e4c0d8931ca6932e149a3c7f317014d161c9875b0d861f3a9a1cc170fe6304a9a0c6bd0e5d4c9e044814ea64b0e246c950dd871243727cbd325264d3e067cb83031f01) (ReplayFast.packedGroup 6 0x40f43ed86990152124c3e7817720523d2a1a8c39125ca0a84043838500be3234425835110ee0d3449e822b01ea1a644778b7086a30e44506832f25ca0a84043838500be212c42488c9111e31441a88d911d3303d45ad8b7116ce16d42e184690d32427a6c8c2d71e521d240858ca18b861f42628c84b10ee21146ca8385027624f410a889e9817314403981b91816028c043829d237932366c98b5a98a30a445c04c0b872205141dc87bd21f247049a44bd1970a0ebc14e8a0916552e9e1c887d097230f0c98a41b98372060a504c3b713370cfc1ed496b87623ff243fc0f510431d3c16b469b8cc2189223cc005017506e60dc818a85f30f0462841b995d601cc1c882f9028a1ef41dd90f92382028c23c80a72502199402f81b90dc63fd42d1869b174631ac6578cb10506035e05780d68d372ad41bf8391028a1ef41dd90f92382029c94086650dc63fd42e19365065e168c36a9271108a212c424887b1192223c34d8c8d191e325c19f846901ea1d3c96c469b8f7a0e4405392810cca05141dd90f90dc63fd402f85c326ca0a0c10283d9127a08a607a8b7083732c0c02f807307220be40a287bd077643e48e0847904522084197837f25021dac05386d50506081443f8bd10d360cfc7fc8ba710e60abc1d5887b112606e4186487f840a0a0c02f839108f208a41bf887e84532e8c65b8c6b045232bc1c288799ff24b34701482196060dfc1dd807305f20e441ed827f028a1ef487c91c108f208144b58bd117761a6c115887910424cdc605496b840a0dfc1dd839107b609fc0a287bd21f2470423c887f97022d6c3508c171c050be6575807307220eec02f934925ca453405182f917462e7c5ea82a906fe0a0c10287b907660f6c6c8833f174e312c1578f5924ea1a6484f87cf0b861cec944878285f301cc1c8934925ca028c17c887f1606017c58b914d050608146ca838502760cfc2c08b2b16b60abc4268e02927b0e140a68f291096042c43b85c3232a08aa477c5c3213d21fe1ec82f890fb170c3b342f980e60e449a483bb05f11a6e34c86a11fee2eea2c0cb9118e60ebc6504579855e2caa114c6990d423fdc6574215858e08a20cfc3b50bc60a741dc81c7067e067c42c893d07b60d5c1ac8325260e09d20cfc33f053a0ed42f18d0902ca02a4089812106ce37da039c18300e6062a0cec3a31bad01ee136807a80e701cc5c1413f85a6085444f407380e62ad4575813f033e4cb41548b031d4e212c43b8837010e0e1c02f819d0cfe2c5c1028ea7109621dc1c38087050608ac34c822900be2edc94087750ec64b1c16682cb1eae3fcc7f341b982264b2c12f419f8776067a0cec283040a08a40ce822a833f0a741ed835706b237dc0b5812080e74b140398ab4833b1a640cd87351d3208020a0c333165504fe02f833f258a2824962832f067e2bac62a8073173e266c4cf8ba70e9a2f0c14180af07560abc10283870f6e029c94086d50ed6097c43e887f111a24b4417889705aa16042bc813f02820c2c0ce819f11de1f2434d81b880e72bac595896b12de2c0c0398b66a5b30b5c16c835106960abc1108c7324a6097a962cc551b864cb295bc2050afd23c68759150916322c447852af83360922458c8b1079d05461c085b101ea0542954c19b0d32091a78cc3ad1e314a663088762a50f02b46585263801e041a41fc1190bba0c3441f8164a257017c58b4a0d854244aa504ccb9141228345d18ca718d630bc0398cb0a227442c16b4d3d8b6e0e2499e8db899a30054005809e998f34f46638cd09a7b1dbc3b88d3ca2133d6c77a80c31f6d352e6a582f299eb1bb4884405fa4c6050c67a83970f7a017c8898189078a43e494391e319014a1e8898b3ca4c7062c889c34122253d767ae87ad1ebd49760028108a227017c1dc8cf5072e444a911c273233609e28dec4cf1e9a343e68792f71a3535261dc91129a130ed46a44d019a12349c25f8d009a1312cc684455d96e215745a64847908e375a67bc6a51a3533d65c18cf70312017c67a91bca26b0834048919899f30e8c1e74cf780be0a7467c818900be488c67ad13519ea33da911c1bb19f30d0467c51cf95a22cac5b38b810bc202b4259934ea30b187c30c8786a26b370c9744cf9a26a33e47fd4d09895a342289accf9226a06246e1805ea26b33e40dd5057832e065413a4ff1a0ae40841138f4890cb09e443282749f2f02e494c4ec980a2469a365c6410d953aee0e5827699eb1ffc8de8dc319e935163e1925c8247049c091801899f3017c1c5912a99cb0eb48a84cdd8f82488a625cba70ede2f525cdc5c1230911e68a68b9b0112312a03dc07b08f106ee8de8d4480bf3fc43de8397239e44d40a1818900be0f240dbd0f923c5017e8e781891fe244d40a18f97072e1ef402f81b7056a0f040dd837293eb3aec76480c301963d320ddc5cb072e3df470c921b269506de4fa81b7040a2e448e78ff1226a172c1cb805f065e3e5c7be8e190d320b9c0ae808325e233e467292e50376337467c4c818fee2e120dbd1cf036d27d68e781891fe244d41cb89f51902478e2e58f7d104e1a2c0534c81a39e32043fb8ca0a39f0d0402f51c18b8e3fdc3578826a29b021c8e04ff180be0cf489a914d02f2473c8f1805f1f2e06ec6308cf706f20cbc92083cf199e22b463083791fe1478e401913523c6)) (q (ReplayFast.packedGroup 6 0x3a46c8c743058134ce157883f875a20fa65bc5df015e32da0aac3810b620552698c399253d040e2e28399012a040a694c3b3243d349e8a28cba9a3b17b490c4cb38e9632ca630c37705ad1a7e34f930118c1345626f85a099ef19ac8c34ccd8eee1532662c02b22dd20be102837f105d330e35f901c996f1b7c65d4cb187061f22657c61b0a7d2ede151863d02860ee410390f906e61cfc6bc862502ba072c121910704e619745db4ca7a1be08aa650c00724f11a7e650869d0d3d328667b8c5e993f1cfc67a4c9783a6091204cc1ab01313236976915098c70cc48e44c51802a00447cb4c0b87360dca5e5d0c126b124f60d682489277116407d48b1866222c243ec38118160542410d25f25a115e600a8011016d0d4603e845c861b1ac436190ee85a70f243df814521f221f488c42298026003c05d407380e6062a0a0d29b01f501ce0c1807302820b4c1de838d0f7e081c0a2837321f20a6402f8c51040e34c405392810dda1d0c31282c1116e06b40098009013e09120a0c18302820b4c0398ab500be2c5c1c683bd05460f6c1978a0900b624f42e18d9f00be0e045e582291092223c1a8830d18e6325c157882086a30e041c683bd05460f6c1978a09127a170c9408d9f0d7a24ec3e782090e921cec2bc8767033619fc1248d6103f50c3649e85c3071a0a8c1148d9f17960ef41ed832f14120d441868b80927b0e341de87bf028a43e484f887d8d62209a186c2af07560e04940876b108a212c4248893106e223c18682d702261d243a78d870fa202a42e18d150112312a1a8c3812592330c666884b011212f4145883724a603620a0c2d300e624f40a08ab4855b1d3c699414183062e0c02f8b1716060e3415181410b6e0e241568351191a2124427888f12661d342bc87c903361a64124435182820e243db813b1a4e080c996874d06a108961d582248af315e416a42ad855a0a2c1c683bd0f7e051487c805b054617bc5c090030dce4a04371887d12760824119809f1ac2002400281fb258219fc5fc8132927717bc80186e325021b9c1c683bd0f7e051487c82a306e6328435c8daa90fb0e3415182ad0516020c65b8b81250217bc80186e30dce21141c487b7077a1efc0a2813b0d7e32841018c630af2227a156c05f055a327c635893b195e21f4425883726b232c264fc2ad191a212c41b8ca7193e347404493591a51329e1c682a3055a323442789331092223c0a083810bde05141de87bf0b6e2c0c6628d9104061d3480187c90daa1a649578ca69b230e043a690fc998b0ab46468b03108a21ec86385ef1b22080c66290029b23020c1c682a30bde05141de87bf0e9a4cb469e90030dce1a646c89280855b017c1568b169b231b8c65042ad85460ab46c88b829b5717bc94087430819364658187b7071a050469382030e9a0e0409d932d06a31afc124819b16560eac1578350994f0e04422884910f6223c63182d5194e097a693c24b0d7e4cb2156c083196e2114424884f218e21ec447893317062c0c1568203014e331636a8cc4855b16dc0a08381028a0ef41c687bf06e60ab43a687c925520b52662c7b7070204ec631825f06a6329e1579252994343e41b982470e8606b43124bd5835a1b141244829a39620a204cc09904892f4e3a284e105810b4e1698b84976f091476481fa9747138c3a3493b97460224657487d974636e465c42d385a6062a2c0c7c1057e0dca17dc0130012027a169c18300e60e342c083b9040e017c0a282d30fd62f4c3de837310fa0bea169c58100e60e340a283b9040e017c5db87bd06e621f449d805f00e616045db838d028a0ee410387bd06e621f4653838105a6364c5ea42d380be01cc2c08bb7194e0b4a43ec38d0d7a21f2169c849111e0a5c1c683b918a205040a282070f7a0dcc156887d0d321ac436182d30d7a066c1228d2719890b4e1c082d505a61d2465082289a4f2124447884b119205041c082ad0106349c3e885a30b8611a411488211a29349e39f9035244600248d5487da6a21f3c88c81ad0e7e21f2662c7f31a4d32361c08c8c996f36e45c14c51871a0a5c5044c4b851636aa5eac7f31a3525ae145896a97970e040a88bca97870e6c6cf45818b02062a5ddc193032a07e25cfc20b0df516062c0912a92771fcc65b458180e60e345db893d0b0231445cf8bd518962f0c05786df0bbe1f6c49d881f1976367c5dd4cbb88a612a424d4c5180e624f45db8cbb170a05041c693470d7a427c3e785c30e92314265dc073194f0e346cf4c5187022cac5ad8b71055e364c605c0f522252f460d58099049124f6039893585460e3450448ef8d761f32039c07315d5228695d884a86a3421c45042d9802a002c04e41b9898a04fe341873480e7062c0398ab4822321d497f40738306021c1c28073072206e402f8c0b1b860a849728351027e32bc65d8a091c0616d4653884510961dbc1d78935119232c42ef84690fb61a6436a930f022104fe1c88dc317a2370c09f87b9170904fe150839114120e1404392e5191a2124447884b11922114506832f1d32021c1c2813b05b223bc157813e91df330c66285b508d10b6634c82210f9e1d2416c435180e60e4460592e5014606e450682a11b86021c1c283b900be0d446578cbb1412380c2da8ca7108a212c3b783af126a20dc4648f590f0a17b465885df08d2) (q (ReplayFast.packedGroup 6 0x1624285435f872e1f52176c35f06aa0bb269dc0130012028266cc19319b1346e2e587d4820b0e5408244fd857213f268bc5ab208d343e01983f299b3065c1234ccf8b4e169466c4cb98442087c7b84cb39b52033c6b54c9f8c720fca64ecebd1dd2034c77a4c99872e4a2c3ea47378c2a1cda44ec193113931ae0c98c6a971b02245c649cd851a0a1c4e644338c2210ca639c5a90b56169c5df44fd8eae136a14ac4fd052931ae0ca81f698bf4224850841d1e0d316631f83ec986b18fc8d942f386be0d541794c2f90a2059260ac08b010e2e3a16fc5570ab62dba16dc2df05b530363df82b524052fbe8f2889081df05ac0774bed850631fa5eec61b0c221d825dbc55b15992e06352901493bb16a42d385a51a2d266e2ad8b3891eb155c574487985de1cec61e92c290530a1c1468ad88fbb174428c47a3801a46a2367c08d0d4221e234fc145193a05da340ce191dc63df2187c5c3201a1f420f9c74f10f9025e157882e81230dcc187827280e72fbc0f9809104fe3e5c039814326921efc1c783bd07b60cbc1a0932f0b9638647be863d0d3e1f943f180970bd61a2c098868117020a4414586cf176e4ab461a933918b11b3e6398c990ee21b3a34fc073265e38647be863d012209fc9a483bd071e0f6c1a0832f0f7e050c87c81f31f2e1dac39d8b81081a0a4414587dd0bd61834367869f04ed1b3e6358be518e634cc64c469f8ed60ef43df8e211b220dcc1368207200630d46178bdd0bd60abc41f8c5883e74d241e18073012209fc5f78141871e266a04bc7bf017a0f1c628869f0fc502465f780911f2e01cc0a193490f7e0e3c1de8a0921f2025c3f187e50bd604c40f981411c323df431e86811f0602f434fc26d193e0dca340d2b1165507ce098926b2562402c3b88d21015a30320a0d349077a01cc1c78f97012e1f940488a0907b617ac1a0832f03e5025e0488073071e4d241de83db068228247cb87bf02821a0404b85cb1c323df45e186b1176e343c26780bd1f4d1a061a083bd071e050c3df80a9239611b470682070fba0dcc13987431b22074c3c384e1247e091204bd349077a01cc1c78f9702861efc04b820706e63644009800f01ca02e494f8d0f099e3e9a04bcf9726920ef4039838f07b60cbc05e80971a3620a40f982ad0f46158c7d4442d8b963fd20a0c09100e60e3c9a483bd07b60d043df814321f228247cb81411c323df439d863d081a1f742f58dab0c1a197c34091cb08591a0613b8275041a02e40028051247a07ea216cf97026202f44ee92b11f0505063b5809126920ef4039838f07b60d0419787bf028643e45048f970d3e050436786d3055a10b45f6926b055e30542f587732006438447a906b0aba1eb4340906e91eb0f942b7442d80e61a7c2e49349077a0e3c1ed832f1f2e050c3df8fb103e617ac801807b085a0dcc2d084e11b211b3e7cb809100e60e3c5049349077a0f6c1a081410d3e23d45f6926b055e3e5c9a483bd00e60e3c3b583db065e1efc0a190f90d9e30565c087ff182a20fc69d48f59f2e0244039838f14124d241de83db0682050434f832f03e601cc9a487bf071e050c1de90f90d9f17ac3b9900307d24382216c07b22aa0dcc0078d9083e72e043ff88f5199d05069a483bd00e60e3c1ed8f97017a472c68d89dd012e20a43d18fa901ce3e0c95885630559025e26891d30bd61de430986f52005024602f8bef00e6050470c8f7d0c7a172c1ce8f9702864d243df83bd05460a7487c83d9085a1f8c3f2868b0bd61b3493480bd239607cc680856d08620574121921b012e02440fe837300ce01b400c82bb239d10b60398f7d1c3218f439d87670d9e197c7cb934900e6050c7be8e190c7a1efc1ce83bd21f21cec20691cb017a1f7462f87b117022d9c58191c30db610b47ed4c5f80e60e749a483bd1f2e050c2e58f7d0f7e43e405e8d9f0d5e3fd2367cf97239602f40398e1909fe34020a0cc5f1ff605041518f9726920ef48e586cf0fc505060a08c5f853a3fea5f6d28717d92496322876291eb32e469d90b91829134639d87630c22459a156c4d1055a32e2268c74d196505067cb818907b20a8c62f814109a223d47cb91ca91eb3e5c367c6d526461b3a268d34900be400c2f584d10cf61a048e98f97239623d47dc44d19f2e472c6808569239613443d287af23a23f82268c3e31b3d0506039934900be317c7cb902909a21f74332892502823ff47cb91cb1a0105060a185270ade17140a049258f0e49bc49244d1a692400c2f584d0a0534d2480884d09ffb44048e58fb99f721e943d88fdc9f733ee43d18fbe924b15b47cb8d01124a2e0a680cd011f761eb47dc4d018f62471a268c56d1f2e472c2688d011f6e1ec47e54ff9867e0d041604ff38af218926a0c6410369346e2688d011f4d3276074837298bf3e5c05e4bef9f2e06224eecbef186a31cc10289dd18e5304e00982bb20911b3e62f8c9d256a304a34fc69f0d9e346c68784cf1a82317c35290669fcf0abc1029282836f0f240a187bf073a06da7cbc07302f23e5c039817926921efc1e4814321f2478c7fd469f8d9e1a7c2678d0f20cd0c7e1148d9081d30c7c0744f97873a3fea458c3a3116111e600384789e53001c00280b89d93004c00780b69d33465c2d04e038f121f926d5c5850bd6459c3e84d9fa396133c6878fb681d3) (ReplayFast.packedGroup 6 0x1efc6fa83170c9e387c415804d1202389420184011c6214343c58665004a38b46e0848d00a2388c225806e862f01240ea8df503d238741b58365064600ac2c98599186e19ac71883171c4a151c8f6431780ae10e403740498092192461b404983aa07940f481a30a261be43e087bf00920c5c13781c10386094417b84350e3e19ac6e2c5410f151c7e8b986f910ce070c17b81c104a209bc2ce87c10b26162c3df85990e3e1e2c332892f1bb11c7e2868403125e372a21ac2f703d210d4325c92f1b8d10d60d186f9234624bc6ee4317809207540f281e90346144c8b984351c3e100c28683170c961f0c1b783650f7e199473e86fa862f009418b8dc08c97075470f81a322e638c48228e25088a331221ac1d503d23874483871e809310d4483843503aa07940f481a30a261be43e187bf0092013c6e2864b1c96095461f8e769c9706fc17b892e8c970dbc1b2864a8093075421a81e506de0d94024864b9d8a09d2024ce1f009245a46e0443583aa07940f481a30a261be421a864b1b8a387c0248dc09b8b09bc0278dca8c970dac1b2864a997b395c0278e1c886b10d4637c36b06ca07540f4864b864a249a21ac64b03aa07940f481a30a261be4015843504de37741808dc6886b37040668e23086a45ba325c36b06ca07540f4832503ca068c28986f90f860dbc3df864b04e631bc6e2826f04aa32f46ed4dc58f861efc6e08257197a38b2637c1bf18de370421a80cd1c45192e1b5836503aa07a419281e506de24bc3258274997b199c37d4c438f3a1e6c72d45138df20d941b58e1b1c66194428983251ca60c048d1915b037e011c71b8dc50f7e10bc3258cc11c961b7c65e45138df245cc2898e37120f19ac61b45139c6609a46fc87bf0e56456c844825105ee14349128e4b13c20c5c6e241a383d207940f681a31c8638cc3d48e4f0f66485471f42cd8e0a38dc3338e4a8347242c0f481e503aa07b4015836506d6068c72e8e27059a39c402785130ed61214484830123460c947468e01120e21bc45e90890a1a04c40b58dd5091e39fc225916e8a2707b40ea81e503d2242c0d182cd1ce23a8462185131d8b199461b45139c4e196c02781c110de22f48448e5d06de0d941b582751d3a27849288dd51cfe02f40b583231c02144c17f8e8d089631ba73ec31704e5310e0f68ea103aa389c3e187bf04a2095474e8c3f8cca1bea61bc7c30f82064c3238624859b07b40ea81e903ca0b32618c2510df52e4e12a8af4859b389c72e87c306de16743e083710b260d942c5836b0326191c2178cf70c4a3a841928667060209d474e825518dd068e3e1859d06e2164c2c581930346191c67b82cc834700ac5c981a28c9f193c3288e1e97271f0c3e081930c8e189433282cc8e3f1e7471842cd859a1c1e3d9879b1ccd0b361668e5b1cce4854318c78f1cc90b363d482cd08931e7474b42cda42a1e7475b41a386de0d9413a81a31cae1ea43d98e79242a39b20d1c1a31cc61ea475992150f663a4a0d1c64f0e0e19dc31386290c561c1c0d1804f24a20954433886f117a422428682ed0f660b34222921507e2322c74384c70ad90bb673084491cb10b3674884491cf9068e70e8e2f0f6648547124025a2e61be41378e2d22c2387a010c4c9098e1c8c38d871f014600845c98ec51f223d9c61b8f251886028c7bc8f511e7a088431880251ebe0f3401683f107de190c2dc8f7b0f9a1f1c1668c3f05da30c2012c02d004a07747a340259ea2196c2a5886910be068c8b882c3004a3cbc931923a9887131c264916c986f1c7c5c984c70146132401089111d892e4e010914d0992131c05187ad005a0fc432186030f423dda468c84f2649008626484c70e3e00843918067222518be3219028840323344278e348043131c051871f0e361c8c2649139186e008430187ad1ec9008626484c70e461c6c38f80a30dfa30dc327841d04023d4c3148677121e47fc8aa802122da3cd2100c4c9098e1c8c38d871f01461bf461b84a1040218bc3d690488c5f032420e864f00861b543148677121645cc8bb868911a2074c31748d18bb2310c5c984530b6a32ec4688c7b918a1192317c28d04420a0c78d862f04e20cfc63d420180ce45b41004c37a2723de47a88f671ee630dc0e98f5f079a03247928271017a05f45994c379ea2019c1008f3d04420324792862f04e20cfc60f8287186d3dce20d86031ee545563018f4ea29b131c051871f0c063b143d68ec2a22745b40fd51018cba19a40fd50fd809a145c2024d438bc60ecc80786df10b2350a86fc6bf0e6142d605890b4a1a71efc95350a1877a1f92844c65b233d0bb61c582ed07b5421e5ae8aed011a2ada837c00f24b941ae1c887cea0933dd43018f70a07b16fc0ae50298b721584869501587224b92805c3c70fc524663578918a00302c4269451d8bba14727fec2a7268114d62da93268043008429a4fe1875a482a7edc20f200118ce012863297470afc5d14fb986da113434c835b04953ec601080009f2f016492d4e0b86fe382a443c385110d22e603088b88b03051c2c04f07870a054a193c355064d343e31c8d0e9dc713fc177448b8156122a767c9f5019203140668ec09d7303540698eb89b570034002809c8cdf19bc3124da980660fc26cfd31f1b3e3b3c0678f22986b121c61a4d9f818a032476147d58b2e)))) (q (q (ReplayFast.packedGroup 6 0x704485890f0df247fc0e18e3d05ee372c02c83cd1cda109472480691bca368411c80751cd10f363df85330f0907065f18411084a1ea43048e6d09fe39e2026cc370dfa09a40268e750dfe39dc33281bf8f3a39ea05fc4ff0f2639e2026cc370c8e1f0c2ce83710b26162c0c98cf70cce1e7475a86ff00050126023802506ca0dac6af8e1d186e06fc72b80490cc2199c1928e6703fe397473180bf186e199c73186611cba1924020804d03810cae298842b08110c5e3de878f1886399427f8bdc838330dc3308e5d065610020dfcc37004a357c1fb81c11cba079c32f867b0cba38cc7338609037e21bc45e91531cb613fc3c68e64838330dc32480251abe387402080470ce610740ff8317079a3964200890b0df245cc0e0917f04a2371c02c927301a23672200cc370c921ef433b862b1cca2f7427f87ad1cb50f3620e87c30f7a0f345f18e6104761ca436543cd883a01043df890b0df245cc0e0840304a2143429e8e6313c23e5c6e343178dfa09a43858e60817f1bf437f82691cc1013648586f9038238f4128864a80931f043df85410cd61e02023c047009a38746fd80491cce00946af81e71cba0c5c32880410f8616741b885930b16064c3238c3719ee199472b8e63017e242c487917323fe20ac8bb8e5b091a01a472c91eb1b3902fe61b86651cc6164c0c9858b0f8616741b8864719ee395c01c80251abe079c72e83170f821ef405f8e65079a06a449240bf8ca218ac3d380bf0cee396c72c86ff08c239821e6ce150b26064c2c587c30b3a0dc43238cf71cae0d743de836b05d2378c00f87691cb613fc43c4317883a241c72b4049804a01346af8e1d008237ec02381e71cba0d741b5920d10de47fc02483cd0822109420e8e5b1cae0c5c70a8ee30c110f363c78e6505d222ec6f14049808e079c0268e5d004a357c152823b1cc20124195c411084a182472d84ff0c6101263148e1d1bf6483437c890b0ed61944024867706561bfc731404d808e01341e681e70f821ef432387930f3e3a7c0c78e8c879b1e7402642698f861ef4134432b8f861efc6b642ed9cda3a4c3338c3684d308ec365404d808e079c012804d04d2241c6bf426984d2241c7184269808230dc3358ea11c1209a443791ff05da104421286091d2e13fc21c404d986e009401e804703ce0dac1b283230f7e19240268e271aae387c718841d065620948b9924708050cae20e806900d6363c00f82391bbe0ba4181c7a91c5d0136012803d008e079c02686651d4235fc7048e7b083a09a443791ff05db01a403587a91b6e007c75b823905d237c2026c025007a011c0f3836b06ca0c8c3df8671009a0bfc70087850c221f042c987bd0b3215143d48e07031f13fc3b0404d8c92079c01285930b32070c436886f23d247fc45e804d0a1a15141768dfd1ac61a1c6f292130822063a176c40308220bb420e8e010d0e18242808de885db10440128d510d0e35340c7c5010c1101363df8784808f0dac1b28323004a0dbc2c987bd0f7e16640c981ff0c76011c61b86490cf2197433082750a9a01347338e311ca6382475a82ff04aa31dc3f58c78809b00f41b2836b064601340c781d586de0d9413a87bf1c6e387c73b830104aa068a0c7c36f06ca09d43df818f1bea38b418185170346332c36c8cc8831f1efc8d1830110de22f40c78e05034609546fc41a398e21db463c418f86021efc28b90fd19963324343879f0dae37b41ff8e92809b0dbc1b2827506d60c8c7198e1d1bf6395c73183090a2e0f32024ce1d1bf6395c4848e66808f1f0c3e0865f0c4900960ea81e503d200942088047009201340c781a306d60d9419185930f7e16642a2878483471044015835d06d60cac3238609242a140417781b50346100472b41a38656140490a864f06d60d94191841106de0d743df84150f0a143421a82ed1cb21a640d144358f5238bc6f786871c0d06fe70e8e63197a219a026c047004a07a402681bf242a10d473384398f523ada21ac79d0c6110063d48e78837f06fc3838e6c879b095463843178c8e1c0a0f6c7af0f2a399a0dfc4190892396a0d1d0330495011e012804703da079472181e91cba0f340f681d51c4e07a472e8e0105fe0d941b781e500560094208836b0646210c1398e431baa094c1ae83db18d90136012805708224a42024c025008f1044662402583da009402480471ce1012601281ed03461be40f48e5d03aa389c0f28e43009238048b987bf009e196c395915b2112219c2a5825105ee10d428692251d39011e01281ed03461be40f48e5d03aa389c0f28e43009238043e087bf009a375412980470a9606f48d1864905ee3714750404d83da07540f281e9004a390c0d186f91cba389c0248e011f3231ba024c7c30f7e012c93e82ff10ce19240de8c311d3900960d191730df207a40f281d50f860d943df836b0a26012419180250ca209bc18b804d0f82164c3df85991bf636ec02881bf1c12241c6fe8545009e1e2c43386651c0906fe6ff85930b321dac18084850a8e06fc6fe825523e2381218bc26f0ca20c5c6fd8dbb08023824180915b037e37f412a84391f1e3812200c7bf065637f4027872b2112219c128850d244a381218bc6510f861efc026c04b24fa48340e088671cc6399c1288c3e804b07541b5836503d2012419181e50346144c8b9802b0f82) (ReplayFast.packedGroup 6 0x36d402cc2431d51013e74182431b49010601786f91216011c328801f03c61f043de804f00ea016461b86470f8616741b885930b16064c020862b1cf23a5467b879b1d6d01d63e087bd00b2070c03a8137085238da0e1c3691cf21e9c736413780ea1044214804d1ce901d6323836f06ba162c2cc86092066142c1258136809f00bc37c890b008e194400f81eb03c6064c05f80390c8e30dc03a804101c610f4230834103aa070c0f6804f0cca39e43c78e7a83db1c341b783650f7e09d439781ed04aa328c3fb8c8283871f0c2ce83710b26162c7548e7519ee07063c7800280eb18a43158e4f1cf23aa4067842b0c1636d2020c041084619dc38b82cc80831f0c2ce83710b26162c7358e8719ee1e3c744402f8082011c00f81e3005e10442118425083a01d405f81c3035e010411c8e3b04de219c0e042398082064c8f581d510ce07b402780cf1b4107b63e1859d06e2164c2c58eb31cee33dc3c78eb483ab1f0c2ce83710b26162c71b8e4f19ee1e3c72941c38386038c71d41c384de219c0e080e381c638520e0ce851cd63e3c6e740e380720dbc1ae80e2817f1f043de805880eb38fc43382ec805f011c00f81e3005e1f043de87a100b2393a017c04110ce00bc03a80d51d0901d60178047186e007c3e087bd0cca033c05f8075009a1e3c0de81c1048624946da41c18f821ef44928ea8837b191c3e187bd05ca06a47548db5090e1b4203ac0470ca201040e1802f186e199403a80bf121645cc3b89088817f03547444075986e199c06a8e6a80b30b94492402f8082219c023826f186e35d41288651017e242c06780590cce19940178dcb1cf63684906807510d637f2017cc37008e1944137804110ce02fc485890f23fe033c02c866522e6070c17b8025211200bc0de91eb0ee236da0dec26f1d2e32cc6e9920d00ea218c6ff402fa1121434328882b1c92454c7048df1005e377202cd1730c8e376c6d991eb24ae01d47498e77249e20ac02c8e04817f01044338c370c8e00e4023801f03d6078c01287c30f821ef402680bf0cca3a94230847b1d261b443d39245124a3aca05fc04d0082219c32387c30f7a02fc3ca80030e36351a05fcc370ce20da4752404d8e1a2f8a023c01f03d6078c0128e431ade389c023804d017e30dc32486670cca39c475089091c020704437891b037a37520e0c8bd019e454c6d691eb1d1906f602081bd1d4219640e182f7124d06f63e187c10f7e199487d86fb05ee09440de40bf809a011c00f81eb004a35bc0f18e270082390c74e886710de033c6d688bd0caa191c8f592571d1a39c441580bf1c01013600f81eb004a35bc0f1804c826f0b8c70a404f8f860dbc1b287bf0cce3e3c13986fa808f104400f81eb004a35bc0f18e4306de0d74323804f008e39c420b8e7f206609946d6824b018a38546ea833d124d011e00f81eb004a35bc0f18046809f30dc323801f03d6389c0f18e430f860dbc2ce83710b260d942c5836b032638040278e7119ee199c1968ea104ea3a741848b92809f07ac0128d6f03c6390c20d84171d1a39fc8f5804e81c747ac230824a817f389c721836f06ca09d474e89e11baa016406792731b59013e0678dac809b012472140478c8e390c0238dad24ae012606a8e7e808f033c721402f80b2038c09b401f986e013c02680bf1c4e00940ff80470f7e1844024866b0cca39c474e801f0f0a00bc6d680c31baa05ac7108e44805f3a74738802f1baa27842088417206639fa017c0310326016403a80190246388200fc50d0a663a3420d802f13c2006c00e801f1baa36b46f48059047237248ea4049809a02fc02487991d4102fe027804906ca0dac0f38c370cf2197c33d865d064a02fc1ae83650f7e0f6c0e08cc10fe632fa0e0c7bd066a334c3ff8cd483472c8419a8b32817f0dac1b28325032618ec0c785930b3218240d18e7b03aa02fc2a141a38836068c27f87990f4a3ada0d1c7991d2d013e0268049004a064c6b781e70c76063c6b18c371aae196c0278d5b06de0d943df836b0cf2197c32e83251afe09d46bb91a3060209544378c75034631e445e850d0dae10120c7c7c30f821a6a026c049009a07040c781ed0f661ea474a41ed847614240f6423b84761ecc712423b883a010c61b86490f7e1ecc3ce8de71d2e007c03588250df245cc8ad840305ee491a0f6c6470f821ef43b0418f8092063c32381ed0605063e0e0804d186e191c012867303fe012402387c10f7a0cac3328533031e30dc324835d06d60f346a58e15047608e42008435083a010c03590c5104a47fc8b9890f22461ea436d8be31d5110d600e801f1b0910063d48eb2879b191c01c80e30a020fd4304843d079a1ea474343cd883a0f3448587a91d661c140688be31b6a121c75443cd8df245cc8ad912322fe0bdc246813300b2376a195c0490f3a10e4134c64703db1f043de818e8383191c02487c10f7a07040c780250f5235ea0e0c0250f6635aa026c647004a01243e1859d06e2164c2c58193009a358c67b80698f3a35fa026cc37004a19cc0ff87bd009a01a473a823b04d210cc39484871cd603446d040698c8e1f0c2ce83710b26162c0c98cf703d901360248047009a018419585930c8e064c2c587c30b3a0dc467b879d0e0e3a5a026c049004a19cc0ff804d186e19240238e1f00821e7473d86651cee)) (q (ReplayFast.packedGroup 6 0x25ca3cec7f712f5100e258840286fb0df445f89cc86fb02940c0832f0f3a1ea41be88c7074e0f3c45690cd22a2200c53748c78f52200c4e2479d865e0e841e183bf0f3a375c45690cd128625ec694894c8ec71d8c6358bbb088e25723b1cc6b0016004487843d5879e203c92041e38fee287a05bc5cb03c5029605283bb128602941ea8017014a0edc00883bb025a0ee400a80b7077a1874311878312aa065405587630506251a3b1cf951f660c247c143d587722532168c4f52529029616880a50f7e0f542c9c8010fd62a3a1eac0a505a21ef43df82d995361fd454542d185b20f54052800b002a231c0bf809d0b261a643b187bf05a21fac50842d1832624640438d3d05a2362a48cc7bf0fd626a23b1c7bd12ed0b6605287bd05b10f56052835d267d0b663df89e50fd6279a052c00b032e00440cc801505b20e443d48373089a030434c8ff701490b663b18197002206641ea82d88ec7251c3b1891a85b30dcc0a182d901811d8e1c7838b12320b6430b862303261d8c492893f129608843d28f3692971a640c987a51fe124fe0c9822704461e948104925924a089c1119026924b3cfc1108f569237065c0cc890f06e5246622690f91232246c1ea8bba9237002c008918092330f54635490f8016004400a8143013a0302485c19703320e3466c844106e51b1e363839b19b124261dd839121f1241e4a880f5127d21c61c6800b032e064c00a82a710e23362480c9a513421fb44d448fd8d923362463c00b002e05fc08348bf877e314245dc0ad25cd22460a5886b82be0602433c61d0022132420548638e920b5a428c00b002a20c497280a0907f260c0458990905b130c302482b89921812412c00b002a02745e18cd08f6716f46f084c70d76252a0f6c29b03d91ea60a187bd073a43e23cfc5e722951e761e1879b8fee279a2c8c6a90f3644fc2c2859122320d6434b479b86aa0d8488c85890d2d1e5e87787968f271de4338478b894e195a0e3c1c720251da64fa8ecf1d723b340678f208ec3022c0448b9c8e3f13042588b688e2f17c438b8fa516b91c5e25784b916a9110e13c844304e51c3613c905705611c1e0068005013d1c1608c83330ee20eb486b46ff8aa64d52368c3f90ab2425a367c7b70b5e228a09bc1371b2512762ec84ad07f21272107c20f12311b2e8a884b125e51a9e31b88908d3719543f2468d8ef22fe2344d103001245ba343c5d7091519ee0438c17120519de2f390a08ce317ac3f0466f872e1f4232cc5e70b7a1f9432a913e84d3400480742418b6203d41344235846a09041b946558cca402488c465180ba1022327c68b0cce1892325c5e5205d19262eb8c2f0bf1191e3c38c0d0f0118ee346807908b90bb61c582ec8c63102c30c845c8c5714048554629805a0fba305c7c30f7a18d43644593803e164c7078d97044e391a012c0251cfe35bc20b8e708b37308c0568bd885a30b446c24593803e166c2c98e168b37088410f8db08b27088c6c5458b9de63bdc20a8ef48afb166c060454b801247d22a0c7f5101e338229ec8dd118d145e2f387e08a270f0c89f450b8bde400a282c33b20250dc61de8370890b0ee414c910688c30aa45044449853a282221ec3bd0fc510e61548732886b089c10f906688030dbc20041d587160752214d1670fc9100e2e985f88803007c12343f7870a1b3a1e6c01f06de0d7414c824686e30e441ed436ba1d6059a042c29901090da61d6811926a50cae2fc88c911f90c5e40f88fd0bf10c4e0578cba860721442fc42f7a19a122a176d2d507b50b8e35d8f7c859f16c43a790e4859b0e6c35e87ce84df0e6c2be426982a2206427742658502081411dc0b1254908e62e182198d7a427a0f6c6bd1ce5078e1ce815c83ab0cec91641bf871606fa0e1c2af06661dc441f41bf856a0cec17741bd8e46029a09bccbb223e2112071c5bd234102fe82f9023044e3d2a042c3b9232101d62de85e50c0901ae2f585a080d3013c9924059815a3422027c089043101362f38de080930c4c04240478c2218643664043805a2412020c5bd174d00e688b85f8805f1f043df866d06321e0a012d1931ace1074735401f804a007c0e981d70326191c61b802f0cda395c0df8e70805f1f0c3e0866e804b007c0eb8025005e35bc0e98d5f186e19b4034402f803e074c0e881d706ba0dac01780390822106c20b86091d1a39fc27f850105de038a01cc01f03a2075c0178e4303a639740218c370cda3a8401c88bf105a01ac00e8dad00821e7c7464041a3d6012201cc02f003e075c61b866d1d421f0c3e0864723363a740e681cb0c921a248b089010a1a37542828e00805f007c61b866d005e1ea43d9879d1d2e09a475b402f803e30dc33681d3062e399a00fc025005e355c00f81e31c3600e406a8e22807300bc00f81e31c3600946ab8041007207ac3e0858b0f7a166406780c91b1e370423e91b7242214ac92289250a15010632380d51c4610f481980cf1b1d00be012801f005e011c05f87a11af500be023801f03c602fc01787a11c9d00be00f8047005e21bc37c890b0082107405f88bd21121434067804d009e1e9c6da81bd00b1013e023801f03c616742c9858b0b3201d40278e910486369a03acc3707ee011c00f81eb0f7e0cf40d481bd0f0a18ac3c78671059e000c3538e88809f038c02782cf0c56) (q (ReplayFast.packedGroup 6 0x7e2172c2e5048520fe2f4818090570a6c87a4637873a346a31ac6370c6a1f32413c567105504ce0048005026510d621a8f4c904b243c413472389621c8a11ac01f04691bfe1d686fe859f03d4167464b850a42d21bec5b906f918ee2b0864a8a0b0e3498e4477876e14121b7c36106dd100623b863a86bb0d7420048119d023732048c3bf01211ea60a1923e868b0d146c14781828e304a3a3c37711611b1e1c38ea285b7007c16d4141876e0502169c39b05a50dbe1b792b2841f17ac6f9820f0d191a6e2f5868d0fc919362f584c187220ef418d4325857a1d1a18dc69b20050bf61038cc283db0a0c4aa4199832e06643df83bd06e506163de8c0a82df0f1c1b9414f874e318c78c410786620abc63040dd873607b2050c331110d005e00b87bd01420e6c06e90f9030a0a8c48540dd81ba02841cd80170326041c48483d107a60bf44ae86c700e61304041814f12e61fe414589551391053e1dc8a010ff227e2083c0dd01420e6c00b81970326053c35e824d1efa209206ec0a10736243c00b80dd077a062206ec0a10736243c00b81068143005c005801501ba02740ac87a902de028448781888143002c00a80dd013a1ea40b780a102b2005c972814f829e01ca0b7c3d3014903760b780dd002e0c9418d8072864b19341928781107e0f143d488c7064a0f143d4864d1b8620444d0483f864a05bc06e8017107e0c6e18d92e4907f188430e86f5014e053a3c0c01702de44b2326c01702de19340c54723850602bc68b464d802e05bc51a832501ba0e740db92e5029d15e62ac8f4e864b005c0c4816f802e24244ae83d3020f1ea40c140dd8f7a188430b81e301ba041c1c8890907a643e42c6909f0d9a1ca415085791225041e083816e86370e740c542e1853e02ea0b7c0170311041e06e81e30c4206540c9816f0f5202dc1e0810703fa3864173834282df005c0c5414f85c229043fc8a38820f05bc7be40dd83c6005c03381ef020e03c4326896d04fe005c2d384bb064a037441a8837107222cc0a7872303160c6c4c14723802e1ea41d083d303120f041e4872312b225346eb47238e462742192c017064a022c3d483d3031227441e487238ffa279a326c01714b6078c326880b14bd193600b8a5b0552062c51281890f520f243fe8a64820f078c0f7806704fe005c08380b7064a193406e878114b61c8c2604781897612f454387238552062a326c325002e20d441c87230c9a282c4e78903130d1c8e52d899113aa16ac783464d906a20e400b810f1306062c4ce831b872224246a4897f130a045e2eb8116821f0e046c941078332064c8dc4017820e0e7418d92e50b7a20c47be8e1910a2057408781430f7a0654005801703261e742f381e30e4e1ca407189cd246607f218dc8bf021f041c0bf8958820f041c4ac810f104a2574391831b0c3a185c005801112ca130c342806f11390c6e0cb87bd07220664412895d07a60dcc2ca804102fa16f4302829d0af24854489410f904a043c154895c821f20c4412864d06360c9408386170016005c311898b14061e043b3810f145a03d43a78f308f03241c1ad810713162094326831b144a20c44e88e351096232441b85b5064a16f43de86210c3a188c00a883f145211744a18867099217f40108a210b4240e426c8a410f0228c43b6891a928712a40c9800104423d349ac829f13d9241e083898b104a193418d8a251062274471a884b119216d419285bd22321a6441f464d9062041c41285bd0332064c1cb88ff22324b9434c83250c9a0bac39189d1131628942da8e351096232441fc46914511c8e1ec895c8c9b002c00b8108864b250c41f431b8b7a185c31186bb0f6649543e641078c9a0e5c4a883cb030222fc418864d06aa0e5c18d83cb104a16f42f48343064a0a7c39187f7002e002c08389071e5626a404389e68e4717a430e80110c46005489f87e501761c8c3c381770a66038a483c61d0c46241c4bd913f0fca1c8c1be8786864b22fc41881e28637193445f88310796078c14f8181063617a41cb83550b7a187430b81950016188c0cc8193064a0c8c0958781227e1c7439087230f9a07f407187670ace460a326c7bd0796193487c860707921e724e6c6210016004400b8623002a01bc2b2856709ca05d24a8c33712a1259631086171c520a8c366471b8e361ca413b495d832e064c1c88245014924260a287bd1211130625d84c114bd255634380ab21d5253619a8954928f093439482449287021c04489d490432084753484789ae09020e3c33d038d0e8e1d188471d4d246e1fc8f6a92330a041e7490f828a246a37fc1190dfd23be4228e34918f1ff44d4479b8b8e23ba3b1c281110d0df62f285610c09095e12c825720810b8640887fd152d078e3b1837d1232231c4a180a503c606041738e19100625da0f1c94705c2243c48d879b03c60de40bd82e1123603c4197819d115e20e43fb89a91297021c0a64947901e017a4a1c94312320e5c463800b002a251c2e5815d01420e5c40692e512e5251e48780a50302246c3ce494392ee200c463493f900620345494925872a40f248dc7bf079243e248cc37d0ec602941a1437d86fa231e052895886fb1d8c19e837d118e0c6a483c90712c90c6e3fb897b00220054940831b2581231e3b1833d06fa0f040ca819704ea1e7437588bf901a) (ReplayFast.packedGroup 6 0x1b9c30b82d92252100422e8ca1016d2616406897492bb12dc4af453d88c614f4275492b93e212d4524460782be181a25ac0b1114d129e25a84a71491235e1e38658858b235c4c2892b058a128402782c509862582162c2c512ba25124c3d2e5138525762f48987132225744bc499d8952013a4c8c5bd0c0920fe41f8604930f2574495854f0ace261c3fb82c507c225e44be8967128a0f2432c839712a6262e3a78240930f0b144a2898582f625024bbc6990e592576401892a92a316dc2d88a7a9293243c472851a88d7232423549438b6e0f843a584ea9257256c0be88d7858a25122efc5df13751f2609d84e88f6705f40bf8980858b04f416287b31286128426184c90f9202945138a2b0bc2235c05689ef114e0f1c1a7865912560e744c647c99286130c25082c50f921ecc09e895d1486299c4bb834f1c521a64274895092870b143e4894301c625f23d9c2c512861ecc07184a10986252405680ab14aa27cc02783c7132a260e1ce865892930e9c4538962809f0f7c97085b5009d229e1ee83df0bc225223d9c7c914e60e9c2f087c9058a250c1ee83df015a454442988571072207c453849714ce12cc54c92e50f660e741cb83e3010626ac509815514f925763e483dd07be12844bb8a73015a25268a391508f931f244b08983058a2f0c2f183b507ba0f7c4b18949015a454442988571072207c6e88497128212cc1ce895c9307260c1f1896693071f244b0497ba02a25ce972839d030124ae1f083df0b6a0224452884511864b8423284bd14751f263e485e31a12215c40f8963114f0f741ef84a9092d1f2605689628d9f41ec23244e987c20f7c2da808922850b164bc82c51006229c4ad817f128225ec1c485af0f6e04f41f083df0d9e229442988451256122c86e92711b72253c274894901061f2434c910c914f259c2dc8943130625ec453897293070ed42f1895b0f6e04f41f083df1305229e26184c9114d260e0bf894112c616dc8e69150914f229c4c184a9096629824c1ca55097a29b2453c9610f6e04f41f083df0b66229446184630d3a28ec0bf88a6905b16ec4164583827a0f841ef858310b6213c4bfc167018e054a4bbc5e10bc629ca453c8a712b316dc2d98992914f1edc09e83e107be160c453884f103e256452a9325132925661ee83df015a125a08dc11b114d0b164ac813d12d225e44bb8967058a25ee2f0896292ef179441387ff12e925ce8d0897c92db0f841ee89658232146c475885b1e3125661f0895901b71dc41d6811901b525664ab897912b216dc4a0817f1006256a4acc13d0bba1edc1f083dd07be228c47289590a31250e09e854f0aca159c4b489670bba1bfc4ab894312f20b162d782c49287177409e83e107ba256428c88e5128616b42d8896112820e74476897d0fe62576972897492b31dac3b68deb12f925460bf89aa929b1d2c2d784ea91db0f0c32c42c587c20f7c3db874b058a23b24a1c3df07c21b3c4bc85bd11b613ac3a4874f0cde254a46bc5e101620f741ef84a1092e235c42d900e89e70e2c8ce44f189e215cc279493f927e02bc0558c06927f32440568be6837706ec40781bb10021fd467f423384660b6a48dc2b102ed244e15281a92369243e1ef83e11145242e229816718f6214a484c33506662c3221accb90869048614b81208f1316f448391190f9a0d541cb86430f124932483c47b18b1240635f910c91fb08141419114918f16d482348ab8506081485f88ab0d8d22fe1de83910b8e002a18dcb0f155603d45a4400b80160c6a260c00b09811936005864c8d37002c34d420f8016083a3cbc00b0f2d193e005864e8d1b002c34646558016195232cc00b0cb1063e005818e90e3002c64c4811801649923fcc00b1d310c3e005830e8fa7002c95e442d801610b2186c00b0619048e00581228f3b002c67a42b180160ac2379c00b21dd1b960058ed68c4b002c408462380163ac2310c00b0dc91036005840c8c3b002c94b461780164a322c9c00b25410b66005928a81ff002c07f41e380163aaa0ccc00b21c1065e00592168327002c80640a580161f4a04fc00b1fe9012e00586248033002c00c40178096496200ad2770fa100460db81888017002c0c988c68017005c00881e3001622fc0bf8870801700440f180a50016004431086170732026c47e400b802202940f1800b002a027c379838d090e3362052c0a50c45064e00881e3071a336434c844d0332005c2c982d8814b00440cb819323ba02921ebc7271ef909f61cb8766829f0ddc0a74195811a4b3c71a4011832a00443ce419587ae1874150895880230f5c30e8197032a1bac1e3827d002200546e180b88c3b0f5c14e86f287af0f5c151861d0de7005c311c93f14721ffc51e461d854a0f5e00b88c712120f5c0bf82a900e6241c54d87f915250f5e00b88c707ae242448583d30c4218740058015013a244c48086f30c4643e448789e515362a4c04386d91b65241e402891a8c47005c30b86210016005404e861d0c4605147f9890f120d246e3f78a9692270aa4463490f92121fac4bd490b93fa1fac5004909918e0f5c0cc85952006188430e82a90de9241e4fe89e5134a271404380ab1b01231e00b88bf917e25da413c5b9104d22fe401895891630e4c606489d89b215842a34867835a4d42428c7330d161cd2015c1ff0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c53b85ad14b91b3e2d285a714ad14ee407853a895f2504027896f095e169c4b085a912f2013c4b782e3101625d2257c04f12de17441f083dd07be12bc3b587dd11ca1b3c4bc87b7114604f43f4c945101205e44ad46cf8d9e25f4027896f07ba0f84257876b0fba23ac44c88e511b606dc7be8e19128a1d2439d84eb12ce23fc4a9880b0e0a25d44ab877b0c2d1b3e027896f07ba0f84257876b0fba23942e883df0f721ff4451895b027a05e44a244af8d9e25e4027896f095e1f263fa897c895f013c4b785d107c20f740db8945095e0f0c4b28956895f0e74027896f0fc61b544b187b3009e25bc25784a512ea4b944b047b387ba0f7c18b84948d9f013c4b787ef100a25f44ba92811b1a25144a789630c0f0ec405784b1114d177e2e184c08b0717bc45f453d90162a6229dc80b147513a65118a4f148a405452844a7938e05e451f449981060cac2324427809e270425289ba840329c480a8a54809f013c4ad842702fe25f40be820112890b161f083dd12510806052897904020b144b4445f85320752162c7b7027a19dc3b582c507c20f742ee895f128216dc48788e50ab21462213c04f12b614f4253842712c21fac3f98979202a25d2213c13b0b6a117c213813b0b6a05f424c445f858a117c2ac895e8933080402782c5144628cc2ac845f8f720f841ee83df0bb61db429d44278f7208041628a4d08be26fa100c42712c208042b089670932129c100854f09d216b430388df02fe160c4a185de8b07160c4d346078932129c1ef88c908ca022429ec17f128113a62d684a70402153c1f083df1c52010434c87490a791266162895f084e12dc4b04427840215841628427149612642568a68893308042b08427094e126453c84e914f602943f98a7c89d308042b0842709321ffc53c44998402158421384a7202a05f40bf89bd132e04f44a8811b14d1109e25382010a9e0b141ee83df09d2181c4a1895f11b2237c3f5911f118225f421390070f3e1b544a78963015e12b424c460789d2177c4bc88df1182129c100854f058a4054213c3dd12be25d425f84268bbf16c425382010a9e0f842758749008225e2274c4e91281160e1f0894c89d305fc25344278cea109a25ac3b10969046e1f083dd07be279405685e1069e046a22fc4b70bc616d422f42018402129e027895a84031fa42f282c5094e05fc10084a10c0a168c2de817d09d212dc4da8a5114a6342c2f183b50712160a274c4b7131d080625387e902fa080222fc3e107be04ec04486ce840313a422f82010c0e177c4d589af1539177e22f860707c20f7c3dc87b30276022423288c3119a229442785e31b72271a100ce290d3208043dc85df0f921ece3d983b513c108061ef89ab153216d44188463040227a2274c97d129238a434c89410f7204ec2ef84e89293117c1f083df0c0e25244d38a9d138e04ec04487b90bc61b3a4a4c7ed135e26aa253c7e9058a0294808817d02fe252425387ff138e27cc1d68a1c92930b144ae80a508be181c4a48a95135e268a4a4c0a508be181c3cf8949138e27cc1d889fe92930f7c4a48069130125264d78995129226224d7c3df00d11fa63f48960934b0c24812499d87221abc04f498588b2012a4acc1fd07b207ea3f4c5e50b761814250817d08f61fa44a2896312930eb44f247e99c5217946f0894912ae1df43f449498cee1fa64ba897d0fda25e2303c959134e16d4531451b87c20f744a441658a360592251c7e90d09013e162895f009e128c2f486070a9e25844068de112e9181e4c28607009e1fdc4be804d12c1181e4ce804f12c2181c2dc86bb09fe1f324cec4a302f6013c1f089610b76261430392e50d760e5c4ce87cc8c0f200c4bc44a38946013c1f089b70c0e1fdc40189cb138e0134972879b0a9e0d641ce839720721d24984898113621b9c0c982411379181e251880d1385128e4d284a30c0e26544018a711efa1aec4068a6c8c0f052c303489d8bca22724d2c04f0946295228dcfff0a3526763a4896712a609044a0492b90a627b2266c0331209128e25689e6809f0b1422f89a5009e128c4ea84cd0b7e468241fc4070812184400283f0894720fc162804f0bce452c4d2899d135e16fc30284a1094624aa4cec04f0bce452c162899c894725144b184a3129d27262038307139126764d7899d139a12dc4c089e193ca2652251c4a309692676524899d131d24ae49589b4809f0b143fb8a5313c2013c4e583a714e6128c4f249e18fee0b144f8817b13c1013e02785b9134a48124f8c4a113e1177e2f185de93db27b44a249f3938e279453849f1939629cc4f3c3a713c927864f08a52939f0fbc1f68005228120fe162817b139e257a027c9e7134a0f2c162817b139e294c4c7804f094220fc2de87f114a1279e4be83a913ce1ee41ef83e1128a04f42d685e31146214c4f6c05912c5279e4de82c5149612dc53489e5815a229a4f0c9cd135526963fb89a512f927564ea8940934b27544d249af874a0e9c4d749d5858a27344af49a5934a25024e8c0af0389273e4e689409253243c49449cd896e013a4e4c6e70a2d26960a185e70f7e269440189791c323df44e2c503052a100405b49a5934a0b142b549a9a23e23624d2c7f708be0b142b0898512fa257c25b8803009e25e44a089a18b7e050c2f28e191efa18f4354868d0a2e) (ReplayFast.packedGroup 6 0x1e540b28a1b142e1bac24f89ea82cb0c34255853b077a1f942c28ba70b2a250c2ab85d707221ef4231804f0b5604ec0b2851b02260d2400a879d07a90d26186836708d50596255853b213e250c2ab830d07221ef423183dd069e0d2400a873f02ca044c235c32d04d60f5618686d5129e127c4b141659286175c1f083dd02c90d26345804b0c9e197473742c59286175c2ab804f0b5604ec1f083dd00720b143ee834f06922394475883910b625fa186c4630a76250c186846b09320ef4285843d0d361e5c3b5880b13862a041ea8a1a88d714ec25a843d061a12ac1c890030b0a027c335865f213e1a6410c876b0b9e118c1de869b202a013c4a185ab02760f742358557058a00e473784a10f5e1ccc1ec8e5488d7250c02789db14b2397c53540399286155c01c43df809e250c2d583df0d321af423544b58f92250a186c4ab0a76250c25a8499200610f42c285eb230a427c18686990d5e202c4a1804f14c229b472f89e28933126429e8942896b186430f84ab0a76405430b859120d6427c3a485890b861a5c10584b509d3250c3fa855b14f912d64a187f5009e250c2d583e114ce29f44f484eb103238d2255c94312922534255891d14f6156c25884b48957250c400890f0a76252446086e3200617ac4a686fd0796250c3f484b5094a12ac4a083e309d123064a689430962230224fc9430ba60f741ef849e9183118c29d890f077a1a6c4a1894d0ba6013c2d5813b07c20f7c46087b30bf21b5447c843d114a1dac3db80391505243e4a1891d0fea2a72460c94308c614ec1de869b10021fa2231c53b12861844309880108c625e4253c391061d118e4a18607128a118c25384b5928625342e9804f0b560f841ee87f510022a7446089c7096a17e44ff88f91b1a452c471876b0bd61f7454148c1928620043fa8a9d0ba6013c2d580a70daa1eca253c463128a184c308853b009e250c2d583910d6a22d4187909f0e920b642c287f5094e29f48018a690daa229e2e987b2894f250c3fa853b009e16ac1f083dd07be13ac46c911f094e284c8018a070daa229a231c9490a76251402789430b560f7c3fa880b1532243c4ab8ba720d6161434c900308c61b54461911f1181255e30989490c2214ec1c8830f1286202c53c82d9094e283a4a4c9431002202c54a4945929225144a1880b14d925264a184bb1291253648e8a709293251448e82010a75251625889428cfb19f439a494192862004531490f8a76250c5308801152a0e442e386c1223122d635a906a8a77250c29d890f12821fd44008a43147e28ac2e988b5227e029c3f185910bd626cc3b58a330aae00e41ea84a1094a285451386f326ae1e6a45ac941128614ec3fa8a431456200451f804f0dce1b8c45a85c3032624ac137879b0d32274c72f8a26916b250c29d89410daa28ac4008a3f145e22d44a185d3009e16ac25387b3140a12941cb92e5144d250640789429257170c0c987cc921f250c4078355128614ec3fa8801148628fc1e483c7136627bc4a192e5144e12ec25a8a2a8073013c4a185ab07c20f7401c87dc91bf103c7cc805d1b0d0f564a185d107c20f741ea449fa01e02c424f44a79286013c0a880f510922374253446b93d2023471a846b1095136e2e187d10f9a0d5c36086af0de61e5c26d879c9013137c95546cf855e0ccc0f945478dc6164208dd13309b217bc6c3894d0a8d01e603c8018809f013c08d896e893f451424f45238bda18740bb43d582323c647ff852282372504367811b101225140bc83d49013259c2d285d50f72057c09e890f12550f563fe895a823725f41ea811b0d9e237c40448e18d1a1a6c33883c70cce1bd246fc4ed0b9619340278010916b156c51748098ab629ea367c3d502361fd436747e98aae2a0a367c97912fa155c4ab89688c0f156c4b3411b87aa1fa42d485f7027a046c4b144ed8aae156c53a44afa02a0622253c3e10b4a13b21eac3d509331fd44a143d5901212bc027891d09322a3453f8a91009e172c3268a3707aa203454443d5809e172c3268a370bd60e741f092e52546254c8a586cf13be38648088a7713ee0de43a48a19050213ac19a88e1116a0f5224cc94910122474407880b11be12642f58957094e2a548a58a710c0e27fa4abc5c50c9a254c29d4499953a290c54c8e1902f240544e58a670bae12ec6b8849891bf202c4078809123a0f841ef8957153a290c53e8a991efa38642d290150d321d2453384eb11be232425d846292af203c4a4891d0bd6255c53d8a3f0b4a400c36a8a71100b174c4024957929217ac407880907c2172c70c864d036e1d2429d8a2f1366452c2d284eb13de2364866900f1455254e7be8e190d52064c3c9c6e70f2525462f584d90792187489981771a3a25362a685631f1d2526257891d150a2a0c404839d095e06dc4df8a6b027a12c408d85a714b24b944058a80923b20044a1477d87921df448e4943809e25ba494c5d3094a1eca460ca6d07ba0f7c453c5d309292266270812501fa4762404c04f133e2024407898c9013013c4cf89950ba612bc4cc83e107ba0f7c44c89ab0bd6400c40483bd0daa1f94400880b0ef21dcc4d389a30c2e0e4445f85df0f9e264c4cb8749094a13ac4d484949133013c3fa899e9013013c4cf85a30b5213044d3480589621eca24cc5a707be126405b46cf809e)) (q (ReplayFast.packedGroup 6 0x35c16e880b12aa326a014c029014205fc3d9402981421ca40ab817f0cda172c5d3829d0a1219b42e580a1174e0dc4173860f01ca0ba4218909f0c7a01cc1dc83e102860e443de83a925121d9c4ce8015201609b41358d9f0052043400781f5081e01bc20886cd05ba02b47d48f931e463f5c7ce8fc50e2a196c37046cd9016348a16ec80b181d039633685cb01422e9c1dc909f0c7a050c1c886cd0dda351421e82dd01ca40d43e5c3111a91183e2e583b902860e443de82070a0a061400a80e50c1d1ece33980728e7f1a1c58047298e5202840bf866d0b962e9c5e185090f1610c433680a10b96427c1f080bd034a035c1d48fa923123f2a394c3e1017a0694050817f01ae19b42e584cf174e01cc2188fcb1016481a339c80b0fea34fa307c1431ff20612118c5cb02860e443de909f1c3218f435882310f96005416e876687c305e405043a985be2de206bd17b0e7e34e2050c66d105e02844b9866d0f6620bc05080d716761fdc5bf40d78b7a17a435d87cd25ca0d641aa90390fca4c243738196814302843078180814319b43d9882f014220c459d828d15d102863d985e901ae20bc3078b3b0cda20c433985bd014218141d4882707c21ca434c911906ea0e5c57487f7179e32d40f98d2e8e531fdc5e78d2525c216d445043a996b215ac40d88ff100a2ba444383a916fd028633688310ce616f425084c900421ca405083e08e5319b41cb88ff120e4462050cae91566231c0548b7f07522d9405088fd24c22c021f0c7f71a31035e33687b3105e20c4307867301461e7c06b81810cda1ecc418879f07c216f494080a70dce1b8c32a8397100a1ca40cb87cc8e531b8c35a871d0de60d0c7a440d787c2336c61d8baf18fe338c2da80d68c1f19b43d9882f106223040bd87290c1e0a343fb8c5c8c1f183c3fb8d191a4a304462e808b09524bd2394c66d0f6620bc418879f07c205ec0d280bd073a23b42f388c11efa1aa470c81430f7a237c40283431f461c7439487e101c610b44e2928891bf19b43d9882f10621e7c1f0817b1efa1a6470c875d16b22ba45b78b65159e2c0404585ad095206c2460c66d0f6620bc7be8699073a20c466d8c3b0116338c254817b17ea23041f088d719e6234602c8853118a119a460c0ad0bc212a4159836b07421964679482f905e2dea0f9c3371ba207cc41c834b126d229e04392f890b7159c071482f901a2cea40dc7f7179d201619b8b1481432acc58a8b2901422ba23f4c0ad0bc2016436b8d26847f08fc05b47b38f662de23eec5d308a627423eac0890f932f2c97047b3901e2cea10ac87506ee0e941028215105d025604a80188e7f12cc69040eb8e8203aa1f0c3e10e7d1e56056890a8f171e2c64d829118491e2e145828318b51cfe612828718751c36056857e8d2f0e040a9451b8bae1a5a01cc51b00711b1e99a88528d2f174c60146738ce6022c0448b988ce731240438bb88cdb19b45be457f9b7e43dc45d42ed868206a417642b3895202b41594347906620d42bf8839068e364a336c80307bd193e3e091748c8f081c14b901c8c1f0ea41d38c108c0f1bcc940430d861a0fca01cc0390c1d146e01c881a87bf0f7c59d851b0c0e191c0bf879f02fa2acc5bf8acf16ca016442988391b723a9c041890115d1181e28d8b3b07be2d64303817f15660e243cf8b7f02fa2b3c1da864e8c0f2d6459d83df16f61a740bf8ab3011216cc5b2846911a2233228dcb3b07be191c28d87eb16fd146e580860702fa2b3c05583b102fe2acc2638677009a2d9405e876b22a2214c42a8839103a3a9c28d8ae88c0f2c040bf8ab316b2181c1c483b10c9f32345b246478ffe2dea303c17d159d1646150838d0d7e1414103873503d6091a29ec33f14120d5c6fb453b815a04da28dc54f071a0a9c35f935d0e6a0cbc0fa86730f6a1d243e3932b1f9e03547d6450b840a0a0c11544ed854e4d72274c45109110bf6152813e85930a0c10286c6856f430c6dc42b3a1d634220d8c0ab01b220cc41a90cd118a0b2424540fd85360bf2077c29b040e0e641e281451d0233740d8862104f21c3407e82b3056e166407744b581364bf2082c083020912ae14383a5040a3a3c6eb449f8ba62d9224cc4b109763432235c3e30ada1f52231ccdd0c8d109e36a897687c30a345f643df96f220045be43dd8e523df21eac5cb04310d9e2f086db0162403c8a2878a869f1754252834988a6403c05886df09a50c3600484e4858b081c1e386eb0536363488388650e8619b4311882a840319ac46f41658d1a2542027c64307d900e64a187f5061a1b54255853b009e16ac01c8499202a299c1ef909f0b8613a44948a728073250c405830d0956118c29d83e107ba0ef40b285ef0b064a042ef876b0cca0b141a4834f0d36012c39d8a6b0fba239441c820114c2174425d8038840312ac3e2853b009e0b344ec8e3504010d3e3718a6c869312ac29d85ef0bbe0b1418686d5009e250c2d58804858b181c4a1416582ca14ec1de894310160c3436a84ab0722118c02785ab1386261c37386e3136e129c34d89bb084e13b445341658a760ef44a1880b061a1b5423181650d361b8c3768a6d093e27ea0b2c9430bae202c18686d5095614ec02785ab02ca2a0480a86e70dc629642538a6b094a13b43d941659286175c405830d0daa155c4b682c50ed6) (q (ReplayFast.packedGroup 6 0x27741e8894f0be6174c19588f68be72bf42a08aca87a30f442f98bb7015a253c65d91c511ed253e4008b5e929b243c1c686f7099e1efc2f583bd0ed20f6c49b87a906822f4c969494984164ae23d9c05b0f6525165af87eb16c1250e3fa83e09283200458349378dee03ec13d4929a2321f3c2e19288923b1b3c5b9491b901620045c3472987720a64103838d058243fc2428865192d072614c8207071a1ca2049c0850392024a487c44d031a242634c89b8920f1b5c57e406b8f7e01aa02bd26d00ad03167db80c51eb5239626f84828f0701f492140c99f6e41540648ef48e7f137c3c14053805a014c03740578e7e1bd2029c05300ae204a470c69716350c9626f832491bf0c842a24851896212ec65643258eee0c9240dc1fb220244da013c1e9004e09223d9c1ad03f51ca688687b3048d1b2e05586ca8027004c00482290a451c963e0860f06b91b2e0568c928ce3051c8ac432980a20ca2320c2a300e118de39988510df5166605580af159515062eb83030d0d112e58487ef160d0e0e42f81a0862f092c320824485d316645e9837284df137c5e98081a5a6012a038c07117860782038c63700e2203c0f086bd059a09bc9a288ff1efa1d542d180810a8212ec3fa8bb319e233ac2ad85d30bf223ec462881a83c3203c0c3c8011681040e18b8cba8103151c346804b0dce19c2038c63703c218dc2f881bb0bd6452c40788df11c2020403880af05d2040c36a818685d30e0c1c08bb08207174c4008cdf026e2ec2038c5f100e20622040c80119d101c61cc81430be206ec2f587bf014e0ba426c85c502061ea42d0815d00e20202174c5f1037640441a186cd0c6e203c17486d30d96266c8408729099606f4392844b20b23d840678ef891c3200464248df900232aa189c5d30625078695181e09143114c0588d888c6f18dc5e186c3901e242231bc5f10c6e203c47589090b860b4c0c446378be2203c31b818b121223ac6678717028606dc7be88a11016237a31bc80f11d624242f8818b08620e6c80885eb0f7e050c0db85cb1efa18dc2d086c311c21a3422e84010a9a0034898815c91bf237c5fb890711c92426405880119f5241e2eb830291d71fd44058cfc91cb320c3438bf691bf156c67647bb91be1eec5f948df815a02bc5f048c18bd6452a450c5eb0d621b0c869868d1be5009e01391ac90e3082c984482f872636f2030c4d90a86018490c482b8b8e21c240dc08911ed20163ce820e8f7702ac63e44318736161c26f87d10862446215fc52f057d1ece01891aa8a13051c86540938a12024c00c47ad8c12226c126478b81f649b439fc20b049505be3df820702dd1ca6366834321091c962f587bf2502029c29387a88e371dcc3df871b05824b4c346471b8c22185430982c122c50afe8998f8f1b0d046e15f90ae80e30f242f5816b00fa0d4408d845d172201c496946378d62047431b43518d220d42366c6cd0e3502066c3808125011c6e4848b1e8e2b03ec89f46cd92121b32384c1a9054a4322370cc93015a2fa2366c33716151b2e8f08cab0e9632a2339c5872495183e36286b3009514262848018852f081c14b82448c1b137c39d854c8b9f368c24444ef8e9613ba074c4b10976344a047c3c5123502061cc8143024a04a40b6816b0c3a03a48d2808f010114268d29198864744e47c7910685770aec1914175802613840ba4499800e043405b4095811e0252218c6c30ecd103e35e882a87c3156c5bb43d18ab62d8a1d4c4bb16a90a6e103829b04890ba625884bb19ad0b9e400880b18310b963fa8801183908de8d2837280ef01dc0d281570cda02841c882a707760f6c16686bd1786002c6e19281014e199412786e322ce361c3798645236106c6151834104b906964058b7a80ef17c4005818280930dac2b881b080530124327862104e9002e014827f0cda002c05085cb213e386410c901502fe050c1c887bd141208dc50681a51a760b9403b41a58142002c3368391046e0ee4014827f1412172c70c821902fe050c3de80b705d235e41b9820d034908de33680a1001600a42e5821915d20a0c5804029805219b400580a1202a05fc24c8b78805319b4050800b1c32172c84f8029072208dc50682e50542405410c8d3b02fe050c3de8a0900ef0b7403b81a5834a055c5bc41a5814219b41c88a0d0b96427c3548e1907c236340d2865f013d08de1f080a10052020c0bf823685bb0f441a09036846f2de45678955160103963798d8c805319b405b80a1001638640bf8431072200a415083b90b960864174909f07c2050c3de8a091af20dcc1068b790cda02841c882a1141a03940ab81a585423634375860d0e661c6c868895882af1fd45bf40d7801e001408640298cda028400580b7005205fc70c85cb07c2427c21880d681cb1a0c39287bb20c5035e0d280bd1f523e9c39287ad1f5500a605082a9001702840bf80d7014205fc03986730cda02841f0817f01ca172c84f8699072228240398029016e020c1de800b0b9e0ea416e86cd015a103c11b815705ce339442b90cd103e23e42fc857509361c245bd440f8cda1cfc3c58853178623147268b58846f386431e85cb02861ef43588e0d046e005402542dd85ba01ca1d4c2dd0d9a1b2c1d682e7901633220abd207052223d2072c0a1053a19b401480b702fe01cc13f808307c2) (ReplayFast.packedGroup 6 0x16c009903506e645ac6c385331eda3d1479181bd04a63d3a236c2310e5e009c34a8283022e081425d85eb20061b54808846d0cf605e436183ab0fba1cfe4008c088cf712ec33d83ab0fba20045e3446d85060814391846d0d4a2daa081c5d3015e040a397c7f516c21fd4118872f022e1cfc88742e98976174c174473f8e5e1c8c5b6472f804e2bc2394c80b17791c964058b5c86cf202c576430586ce2db2130c30504c1023671a808d182d08761c386a50f6e38d40468845109634f444f887704391c6e400880b18c91bc64008ad48d9320045ef46c390022fc234ec80116d51a564008aee8cf720045d4467390022f5a32bc13b109a49c21a4cae506922af204bc3b30f72025a320c15f030518962e5864c8c1716ac2d18c730c9a2f022e6c3dd185916462ad8ae68b03022c5c641b38d7206ca2afc55f158d095e4008d2c84ab095c7d382551f351426284845c8ac71a743508aee8a87237c2a145498112022c5cb453f96da2c248078ad68a131a541b944f38abe156c5a44305860a0d4a189c313162512d614688c683730a940dc415b894a056a15fc531057d0f7e3e283de890b0edc279442f8d863fea207c39b081d01de0138076877f10bc80f4121840e04820e3c3bf038d11fe14f862488db0e1433d444b8b5617e2216c39d085908c62258b55096208c21eec54707b9112e25d823087bb0e5c1a782d90b0e1f3c35a86170d1a4aaa1a7c39705b21f42118c80f15ee203c1188187158a2cd41ee8b43069e2cda1eecac51f8e38647be863d07ba2cfc218c367166d0f762f585470d1a228459b43d3874a2aec5b0876315e10f361408aec86bb1fd45a14231901e08c2174c5f9107609ea172cad91c6a2a8a160c1b703150a5e2998d8684f7022c1419358847f0e5c3ad87ce8463061c118814b166e2bdc59a815f036e444401388fd15bd08c65548b3704622bda11acaa91016404494080a7167e2c7c3bc87730dc6185c4958b390d9e2c341cb82d90f9d08c6013872315bd07761ee818a802300440c541b5866a2bd206ec82915be0a0c57b4031836a00d401880b681330ba40354071889a24247dc402f97860f4c7be8231047d009e0178071004e14141dc8299040e0e342f88d6501ba03f4480809901261c940c18591056217b4238847f0a11037603880270be200bc46080dd05ca060a06ec071071a009c28283410532282410383b90be21444174802f1aca17b40bc80dd016605ac0e486bd0d5a188c22e87c106e6168416085cd0ce615342b1832281bb1414460808503a603741e8402f886200ba049c38d0532081c04c88b7077211b404280930cd2074c2c08949009500be2f884cf00e2009c14c890f0a0a0e340ee8235016605e40178d6103d20a5a11ac3b9040e0e3471082351a8a0dcc0c283cd0c7e1b2211ac50506820e3414c8a090772364413d8728805f01c41c68027040e0a642f884cf141214140ee890f077205e40e4835d05820dcc11a860b005e07ea1aed28104b90b061a08299040e0e343a18d9105f60a5c18b81d3033212120eec38d0532243c5048207077214141a082e908da021433481dd03a61da44a486f10f7e17ac16087a905f509be3718236804f009c03882a304de10c40dcc6bf03710b063f2871b227d09be013844b04de01c42f8818305462f0c66184b5041606b43d9426f80e20e341518a09004e17c40a285ed077605e41ed81b10582112c35f835d0e5e1cc433f867903d609bc87382488897009c218cbc312350b061c6817903620eec00985ed028a0a8c50484310dee14fc65786bf05820d745e892d306e61bec10486670c3a4a4a218c2a3071a0eec00985ed028a28243f287730ef2016c6c8871b0c1e4b4c5e88237230619fc0d6895885cb0f541e8402780e20b94013907308621a0c7fe83d0886301c42f88641004e41cc26587310d7a0f42172c071004e41cc12ec7f510162e22122c73f0a9106ae23c91aa82eb202c60d415b8ba6195a013c071004e02f41dd847904520e34151817907b646ac0ad805103d24694122415b804e11e403880bd054605e48d585f1071a06c41dd8a09124e0f6c2f681450452056c9408caf1ff24b4c37d86670a9a136421883d082b70e341518a090cca14fc3c5877302ea1b8c04ac67f0095009e3208071071a2824013865d121a190436a80710be2056c0d586fb041601c41c682470be207ac1ed825d077602520d5c3bd0dc619fc34d415b86ba243c1c686f70dea0ef4225820b07b6253489d815a804f1904038838d1412009a04ac3d505c9009e3208071071a17c404a825d0356112c013868b0d721af43d9c23707a320043fa8b8a846f0ef434d41ab80e217c41c680950362190412e890f02b605d46578183071a17b41dd801302ee3fe4094881b003e06ac11b4175877a1b8c0c187b30d35056e487838d0dee133c2f583bd0fca1da417d871a812b190448786d500e217c40bc83d108960f54172838d0f7e17ac1de935d0fca1b9c37181e90ee6188c39a82490996056c03681750129112e1c686f7077a0f6c49b81e912910f46038864102f217c44a683d507a2112a29fd0fb0cca14fa225c6d505cb0b942eb844b128a16643438857103e32ec2f9c7f516d90f4603885f10c8225341ea81790daa1efc2f583bd0fca1b9c37187730d1a188c0d687350492128404187a909b2)))) (q (q (ReplayFast.packedGroup 6 0xc16052830507371fcc5b04305814a05f41828af1157a1fa45724305814a05f418280a502fe12f43f98abb16da16d497742d385a60c163f98ad685a71fcc1828b0880930c5c1698049167e0e6c5768b5d0b7a0e845828281074a0fec55b8195110e1a6419b9119072e2c621fdc3a1160a2bb45ae839d1efa23b434c8b2d066a19cc457887507ef022c8f743a195da0de45ae88d7224a0e5c1ce8b690dda1bbc58c8ab70e5e421c2da884b11920a3423481f30d3224ac5b9439b8ff601261cd880d166a2bdc56f828507ee1a84554839d07f606dc32c8ac5074212f4045804887f72cd457b83f7155208145a1817b12d62b121cdc80d166a2b7c350808b07362aa42da87b31c690e6e4068b35073a05ec46b8ac516861fa459b4345822622cc8768d8685a71fb418b83fb160a2cfc169881b073616f42f381e31c3206dc59691190c7a2b4c35880ab066a0a1c5ae8b6923be403c4508857219a1a3444088ad16f60d140b442d3967e0b4c40d43fb87f6203459a47ed862e1fb441d8b3e913f212c464884d88d22da241dc39b11ae206e3fb8b888ffb02b45b447fb97121fbe3fb8b3e8fdb0c5c1cd88d707f62cd43fd8b608fbb0fc400380050c611f4e32882768db31b644838b088ec72aa459c80f5161909de333913904ed0fee1fd84308db72c9419a8b368db31b6c36c8b6c836b06d457b4431901a1fcc5a142d38b7a0b4c0c043fb862e16f4169839b11ae10c440683fa8863203457b43fb88622b121a3c46916cd0c5e0398761068e0fec3b08317068e1ffc576817f0e5e212c46487628fa3022c0448aa0862f0d1c18b83fa8ac705f456443fb8ffe2d7218bc17f0ac60fec2b18347156e4c9442290cd062e1fac5c443fb82fa2b4a18bc31707f62c122b1c7ff068d134e0be8ad687fb05f456b831782fe141414c8071040e0e34803867702de1bb4377874300960c5c17d8ff8868f0d1c5c58b8716be05f456a87e916d50d1e5c38b5f02fe2ae42da834715de158c1489271070a0234422834d02fa43341fe8ad4868f2d7c0bf8ab9097a0ef42698b07068e1f3e0be8ad4868f02ac1458089068e312a269c38d200e1b5433b87bf16be141414c820702fa01c418a8b6b15aa134c59747618ec2200c3ff8b3e8f67212c4648469166d134e2298ce50bc202b42694763a17e2da23b0cb87101a2d02024c0ab00910ff68a88b6a87f7403c5b4430f861e2d0c5c4880717150c3e18787ed0ff62d02187cb3f0fe22e1a072cf7d0d6a4a8c2e58547073a050c3df83c307c203941874211a50208443c343e18a8e0d3c14dc61107f500be1f0829b005e0dc211fc7750de6185c11f43fb8dce1e5a01cc3fb07fa00e2392c87b23b51bd6867867386f20e9448c455b8be20042108c0a70dc6370c94083c9028a1efc39d8743059a0dcc108916b0ab512661c684ec82bb1f4c0ae430f8f2e1b9c3c0830f0c2e193c90e8499042100a601487ef0ce50d661ac83da81cb151c07286b5223119ee03d82110ab71e8c6c3447781f61bd4334847689731d0c0b744a5867648aa162c2c502dd0f8615a833d1db10a6e70c875b1efa050c1c58c0d03aa1a3c14d871d0f2d0b6616682190a8e0b642c286e7200508d63328462846317442e98d24820708c43928103118206f4118c231046a1d8425284b90f6508d6118867b0e2d08c61f087611236156c11881b70462203c11a455b8ec20f842f68027123605e412e85df0ec620e447d880b16d22adc5b985d30ab6112a3d9c80f19cd1d8608188c10cf61d844078b428ec319ec3fe810311820d7233dc027020623041f081790fea2db45788abb0ec238d442588c911ed0f861f081030cf61ea63fa8ad68cf723042e6c80b15a50f8608185f107c217ac1e3867b21aa1f942e6891a8f1718fc321906a8ec7202c397467b820623041f0c25d0be206243fa802715e2022c25d85d70b4e17c41e881831efa1a643b183e10cf617e23b1c3d11efa1aa470c863d020623fc01880508e5f2bb471a8ab68cf723ec462860b88d22db22e6c6ed0dde10b40c141758fea05d22c8c3411a91083614f86e91d75056e3fa880f188103fe40f815a80a30a841dc819303961ba433c81fb04ee09d402891fd041a03fc05b44a78fea45220adc0ad02b5072e0e584a68537172c7be8047069d08c640788ea80531fd45eb401f840e0a6c7dc8317003e00a2081c103046211b64058b048463164423682310c9a172c2f585df077a1f943bc901102060f7457a8aff15461b3c5794591820625022a4c80117d111b608182538fea2c22081c231020615d42d185710b4e16a42fa872f0fae17ac801864d0c161b540bc8c0104d234420dec7f516c1040e11880270e5e17ac1de87e520061de436a8103037a19342ef85cb04a619342e58aad0e462d52129d01118662e54623880b0d9e173462641bd837a0a0c102825304761c8c236817910023002236c801177d094e4008d10837b2004627410384621cbc013846d0c9a172c0518103037a094c1b3c80b156d0c4e4058bc484a70fdc3918b68837b19342e585eb0bbe400c36a83bd0fca1de480883dd037a2abc558855b05d106f671a8723108a447c5928b630d9e0c4a081c5eb20060ef43f29011004e0d9c2f585df004e164432685cb0b1a0e4425d86d50ef20ef42f886e304de0f7445a81bd020615220dec7bf0306) (ReplayFast.packedGroup 6 0x2ac22985e125be01141b588570c06019c041881f1b3e106c24b41958daa09a20c2c831054a200c0af8287015602f45b584a91f4d025e3798dea804300540248097030a1e7c0108adf168606545a08b37217e230c46690cd109e0164992912e832b008456f808b032a2aa42da8e351096232459b81b788a612a423241a3899204fa0cac79f168605ec7be8ac50d322cdc25488d083232e2c55d8b6d1c6a064485f402180421e7c018c7f710062e2a010c79f00621fdc0db879f01160a340d180a3157621ac56b829f032a12d47a680a9099200841068b6d250a3d5420584931e95068e3cf817b1efa2b5c35483a70f3e085c6eb8335066e2cc458e81c70efe068a10bc79f115a433496f8b6c836f1e7c0db803083931d5430b41b781421fdc3cf808b051a06dc051829f032a3d3426486030af22d4a0dbc28d01161e7c0bd8ad7074e17740ca836b015a2db20cac4a916d906163cf8b610fee2cd20a7c7d3080d025e00a8049012e2cd40a787f716c1025e0a7809715ee1fdc5844097829e025c5a18adf11fa2cda04bc14f030a025c3f888ab16d906160db81c9036e053c1028281030a053c2de87f715760f4c0ca83370d32446c58e41b782f6053c0db8af1157a34a442b881f196e2b920dbc14f040a0a040db8ad7222a2b2a0dbc08b050208140c28f7d0d3247bc43990cd1a5214fa0c2cb8b222a2daa0a7c14f166a2bec4018b3515c62d7c2de8547030a0604053882516aa1b541cb80af09560cdc588418596be06dc072821715922c8c00592d1219a22b419a8672829f053c0c2880315ed06160a7818515be22ac59b41b591562aba0c2c803029f053c56f8af7030a2aa471a884b106e09ec59b41858506022c5a085e7036e03941ce8217158a2c7c32c800b076202ac2ee836b096e1bfc6d788271671053e0a78b0715b216f42a383791052022c0c282e51546212c2da88c90302029c4128afd0dce0e5c2348af30d3224ac0f98afe830b06dc0728217157e2bd400583a71e32433445681b51bad053e0a780a70daa1b9c371817b030a07263e88ae515420a1c3e44185830a068c55c8b6b1c6a430413d41a38b7a0d3a0c2c281074a061413d80af0e4a20ca0c2caaf16260cdc443414f830a2bbc55e82870302039410b8add0016053c37f8adb11fe2b9a0c2c18105020e940e48185094213240d180a1042e2dac04580ab11e1085e4a989a083474b4442b90cd106e207c45686730346039413d8b6a8347177436d81a308a602c436e4185839216fc1408379074a179c302818520220df42b289a116a22cbc04580ab096e0cd496d80d883930a041bc83a515aa03947be808b15861a6419a892123dd06160058281074a179c96885dd219a22b43398185104e07245a8808b015612dc1b541c981ca23fc366418580164b4486688ad0ce6214c46d88750b7e179c302854f030a2dd43d285ad09ae13aa0c2cf7d0d320fda04bc7f115e101c63f58b4280631fdc578401580920c1400a803101222e0c0388dc318a901c60248305002a00c40488b83054e01c462a838d0589024610382a7071a1ef41ea82190d7a103c1668a0d0b1a072417d809105b900c61828b5b00622e0c04b85b302f22d9c55a8453095201a204bcb5b00622e0c5818305009200545688097170a34a442b881f196e2d9a04bc05f162e2c0c56880ab027a16cc3db82a7071a13b41978b6708a6178480784a910a6215c42a8269125a228c40f881d0daa125c839843d16f21dac287874d19621ed434c8eae80a309bc839403196060c140248015054e0e341ea8239156a0b345b8874900620eec1ed832f00be2c5c43e82af08c22caa018cad1054e00c458b82d903aa2e1412c8b2a806308e45b883d5156a05441698844802b44ac5ad801515d62e0c3a68e2b1262232485f8b66802b2bac1bf8049060a025c5ad8391141a0cbc00a8dc302f22e1455a87d10f7216d471a884b109221dc464888f08c22cac15783af0cae2d9c2348699042e086c83587491c150056568813d012e0c1402483910f7a2bac1bf82c307722d6c28881830116172c7be8e190d321ad4354803106162cac1d68185055e01445c28b710ece1ee42d68015040622a44668346812f44ac04b8ad115d62c0c102830516b60dfc1d08b830d4a05e455a83fb850602321d0caeb1606081404b8ad1060a0a0c1858b2b055e0eac5ad808b06fe05e41998ab5014616d432b8d9507b2366a185c305062e012204bcb0315d62d6c04b8b8322562bac3a68e2b126221dc1644097860a2d6c0248097225509663b78d4316cd025e58183b1027a0dfc18b8b2b0666070c1578b7907422e143b785e3012e24e442988950fb6342412c830a87432c0c1d8862516ce323455a431787221182182c317167a01241828188862f2cf498d8b3d16b6017c58b837716060e9419b8287079e22bc41c810f156a22b4866831715a206dc6404317967a0e948a88b66860b370c6404185918206145bc42d3a19a403c5b3418583861bfc58b88ff16e10126039831700920c140c2817f05a62d7455b8b05014a2e242da8e290d3205f45698d290112214c462884c873734a42b142d3814a0e6c1828185014a05f41694185808238a431e83910b7a1ef41dc8299040e14140388185002a05f42218e211ff10c161828aed16ba38a434c808b02fe2adc39785b5113d)) (q (ReplayFast.packedGroup 6 0xa047a042c78806233c24e42c58d7e4c120ddcdc303750ace3bd87750b260a6e8b283e913090a2638e80a6850b3c2462f84191df909ee01b83f084ef199402542178b1a165410b89ac84eb0924125864506c2380a108c135072e029c0db86e7042109ae35d854725ca24ac1aa86e70fc6197c396426184ee102a12dd28906aa095212cc5b102aa0b3c26b808311b213a44524255a5ae065c3f241958a8e0a6c0ca42419f1e4574399423f89b201aa11dc23b09b61abc36087530f3a1e5a0dac2cf104606d211dcfdb09b624ac3ac86ef0f2d085622d8018829b20e4783814d0aee0852107c20f0d5e1b04402868d0eaa2022107c5c706be3f6c415875b0dde083a116d03123b508ae35786c10de508761b9826b0659085e32a87e4839714747ff8fe0832b151c49581930d6a065430b41c78dea403a0dbc79307b904d62a383e1026a1dec11f41b5870221fa0aac15510320b3a083c10722160552083c0f50e9e041a0d6c68d10110656379922882c3135c2a9898a82a7166457e80ad157d022654f8119154d01a626b84ee80cf17648ab404980920f3459f404985120a1456f40458fae10c43f74021a27e1f94900866501f61e1c293929a803f0e5c32c4015809200540108045106201a43cf894502fa01a4418801f042e0ff200fc831071a0a9c0be879f077205fc282801f02a61fac04485b510620e34153817d0f3e0ee40bf8505003e0ed42f18b6b00ce1e5200fc20716da2e2c55d85e1015a0e2409b8c8d0daa0eb4432801f166101a64188069128a01a41c68afb02fa2b2415380ab200e1b545aa900f10ae1184591817f155a20c45af8853107236e4041881f0dc6179c0b08b59046e1ae449e41618dfe12745ab8827168901a6153817d106205fc0b082170fd601a20b0c17d02c2065489385b3264a022442588c9036e2b2a0cac8310f9d0586153883100d2065441882a7036a0e243db813d02be0e349928845218e433443d853f043a403c96890070dc602ac1d88b250cda1b540b0823704c21ae40d686a2836b0e240af9325108a433429f900720221b5433685dd25a214ec57e419595462aec55781c7200e114c2f0819480d32dac2f08068811b497c245406995722c1c24588531072043c29a8b1b01e20bb2022c021002a0124022879f00d22514571804502fe2ab41c2808702761e7c5b087b905420ee4714804102fa1a6435a86a915920ed45aa805910a6216441c88751ba205345ab88ff0ea6072c588862104ea080c1a982c7045901a60108015009201143cf806915e202343f58aee811b05fc55085b50f3e2bc43e88e2902fa1a6455e8ae5217a0162034c021002a0124022817f0fa201a404681b5043705f410bc7eb15a906d6022817f0fa202341da8153070a32340c8c7eb16d5054e3f58ab8811b05fc714817d0d32023454f85b51c6a212c4648469159502361c88a0d06820ed47148699072228342de808d070a38d4422884b11262324646819102a62c4a0c8ce290d321284233415382a61794302856525ba2d1a0a9cb650e0a0cfc592408d876a04f41c88a0d065e01043a487b902fe2a941bf8aaf00b20acc4298859111a39440cf8353055e2a9a034c021002a0124022817f0fa21e7c55d83851b26212c464819102fe1e7c55d85b51c521a643054045808a2b8c57d8205050605fc556806916c20234429839a811b0e14043883910ea3a9c1158b5f0d3238a2034c283040a401c36a8b550476158a022c04502fe028c034808d02fa2af2046c069079602340a98e290d320f2c10288f3070a0fea046c8f3036a0e141028283011a1a943e7415382fa2afa034c15f0bc601a42f18153042e1ef41c88e2900821a64354821b05ca2114866821c84370ed42f1815f0fa20814154844d01560a0c2458f1d10a6215c764892f22d620e444082dd1e6638d412d8f4905fe2a9a10bc5e302be01a42f1831702a7054c0dac7eb160d054e2458853107221d471a82c9157101a656c8ae509520d22022c045043605fc0a980690fa20ef40da82171b72211442590cd10ee087480782c915c9087657e8ce515e906d65508aa3036a2ae2022c045043501a65788b0915762e2c1c286a500d1086e1e5817d02fe23cc55e8abf02a60e14141820515aa1a940464045808a118210bcaef042e23ba0a9c0a51c522bc45848abb0d320e14034c20507f501160bf87d1076e0f2c1ba8391071601a42da8153108a213c8668933042e011480883df0bba122c56c8e2b0e9a2bca10bcb8b160e2bbc14180ab256d01a63e88aa115462a9455c820505061d342d98b80808b04f45788b09163a08141d8821c804300540248021008a01a43cf8b4310621fac5a040698f3e20c40184045802a01240108831008a2d7c4018b34808b00540248021008a20c45a08217158a2cdc25484530b6605ec0348aa8842f20c45a0807115ee02ac1d8813d02be20c45a085b30f6e1efc2f38b37017a114c25485e122a209a442986d51072228c4d6913f264a13541aa8361155216fc2d082170992242c041916d128d085e36a8af7054a1cc4399825508021c4a0c2c7510481011600a8049008a0082033c4a916d501164188067008a20c44018184838f12a4557418595aa0a1c0bd8ab90faa2daa022c831008a019e4018b06808b057c1528831030a132405e880309420e9c5b58b51050e) (q (ReplayFast.packedGroup 6 0x8ac3b385690f2e0af4327821d00f6152c8df8fcb090202da04fc0270b9a404405e91fb0116009c405893f013e002c5e6409f90160ef410b8391004e1efc16185f10aae04dc36a9003087a16143bd8ba7213e027c115811d0d1e1c5c26783151f960dc47db85030f5e3dfc7e682cb03ce000209bcb69096204dc2ba8269160904de2a08b0481330a8c0a0408b9236009e0458dc303c205e41618099202a04dc2f785df202a0e4405392810cca370c0bc8027054e126416686bd049e09d40d58d86826f17bc26085a30bbe069408182cf05be17e447d8839026e2abc5508aad05d22a8a09bc231021e2b8a04cc08b1b86250404c81e10116029c36a8179075e0e042d580770ba21a740578137058e0e6c0dc880116a102660458dc3128207840458179030d022e0f08099202a0cac0458103159d022e19582c303c2026412b8305202a17441818f7d0d3206945658abd01162b22181d015153e0c0c1a985d10d2e20e447d838f17fe155c25d844a871f155c201432b8586078404c8257060a40542eb91f91efa18940058699034a070c18bcadd16462c94045c5570b4e022c1958468860b009c1d04257813217c40728182813347e40f0838f013236344608461141a0cbc336876b0de234cc12b409983c20e3c23083f703c20e3c0a183e120e6040c36a826f0b920aa41858305128207841de90730daa0b0c04c82830d290c1639f86c90abe1b0c18b85488133175c24583b10156215c440825f23b6080c18280990962114413443e187c219b21fbc1e1071e118403b83e184ae070c37841e18ab60782163c555058d075e0eb824887bf0ddc67c41058cfe04121eec6c10d5e1a321e9c16116e50f364058b18864f0d5c19343bb8a1a0b7c3fa8abb0767211c5bb43af90022ae21d5cf19164a403c57a418589ae0612100c20125010ea6373873287430ef41c882190d7a0b342c28929085106ee0dd842e80d316bc03442698bc209a21cdc94f00290c2e35b830a835b18540d641a5834a00521cbc4f30ab90dfe1c88a0c842f0d6c10b4091a02a02420f9c37b03e50dd621a800086bf40543c583ec86bb021c61c4169855e0ccc0b443538b56169c5c741b5855e0ccc0da42dd8b3e0b721a7c699089a120a181c581182a2f6a17dc4f509050b9e1da83ad16610ac61d383ad163d036e1c28c171e0d00a62f880db03120b0c0808028848b174428d406b8a4e01aa118c35308950776241873482b717541184157840e1c24356847e81df105c84840e98b0e2222070c0e105e1036e161802902ae370c06d88ff07a1036e161802902ae370c407835d0542075406d82c30052055c6e18245235e14343c283d105be17c42b480e9214a03bc83682a103b903be161802902ae370c15880ef02f20d74146815a85630b0c01485f10202062a122c2c30052055c6e1930d07a1069625883a882af0b0c014810102e9036e1618029034a370c0ab80db034a040c80a82c30052370c1e841a5848a040c0d2416589b205142e0806b08b20592122c91b01b6160c12e4135848a1512080c38b0b21036e16180290be20284081818b005f0f1444c8101056244d42914029805204d4008835f005e1ea412e83d111fe40541c580e908c2143416f85d10d0e036c18140e98fea03a206dc50d05be15cc2d380db164500be173802e84af2004597402f8be2060c48d88ff05f6095c01742fb8e3e173428682df0be215a409882fb023215042d28b26805f0cec01742fb817a02ac7c54257877a1efc1c585c7042e427c17d822b087907b659c86ff163d07165628f19163d05d6407880b167d00a603b817500520d7c09a80110cda40545ac8acf022e2ba20bac1a5005300a40ba41058d6e1cd2014c35f026a0d3c09a8103038a0dd40819015004e041412b85ab0bea00a425341058206405401385f7094e17cc391802983da041401443758bd6400c1f4826e838b009c1738103202a250c12b85a90b4a0dd462b81c51a6d095e2eb848b219a23e480a84030fea095a1bcc28323b50d3e12e81030bd622fc01383b10bae1c6c839848b015608141418c26838b0ecc36f81c482eb0d7c00881750022040c80a86f085cf0e2c1a7417585ce040c2e3864d02e9018e031854286eb16a42d28d1e826b04d4579435f8022366209ac01108da2afc40087f5160e2c2447f8135036e2bfc57a86ff16010d3e1a09364851f0a3c56c401180220d3c236435391a6240a1a7c34f00222bcc1088940869f004412943498c364a621a3c801163500461a98011101e0d1c1a780770ba2029c36a8b0d154a16ac2ab88011636160c5898b1108a60d221a9c80f00220d3c56d8aa50e462c4a1a7c17916190d1e00882d98fea2c72015c1f9005635020d8d16b05b5004616c801103620d1a1a4c349119e100a1a4c4b1015e126a1a3c34702060e2c1e48145014e4a0433284630d2619ec23080fa868f05e42f788bf030f20040c3431787560712185c4c50cf90c164008c5285f711dc3498484836317c41c581790361061e5778ab90e462daa008c2d9101e061c2f88011085d061e1088186838b0a0c10285d3015e12c48ed81c5110615d446a840285b30b64172817905db1fd455d42e5901e0d7216ec59d1a690b6640785f30fea1c8c2f88b4321d22bc20b2c3eb07d20592169c65d0df50b3e2e8849e85930cf43be428186f2) (ReplayFast.packedGroup 6 0x85459082af029a2aac1c082c31092223c11883330d9e0c4c1e683bb1a090c4e10a8b21046221144498015202a131c0be837d17fa1c146834215964208c44228893029a2aac3e286cf002a2d24263817d06fa2b1c382866c829b041c0bf8230820f2ccc4068803169e041c00a82e316a1041e083880316a1041e55583d5002a085411883cb1786041c050831b074a0dec1898c45029a214c45792d11bae2fec19b83c9003e2c621bdc01504620f5402684c704d615aa18dc3d5002a08541188c8b098e4c341358c6902c23222083c01504620f545e18aab042a4044590831b1916307c263930d04d6021c634810719110c6e14383d520222c8419a821521b22aac1bd83cf115e20e418d814d802a2f0c6228839029a374458c88ff1a050c6e11883d515560dec00a84c725ca4c3435d879b04d6151c1aa831b25124c2c12a4195832a15aa10ac7f707be2d4a092c1450bce1efc5cd812502520fac10a43df84621e7c4068b4e87ab1fdc5a943d18d7e0c0a1e6c17f06350eee4318040876b161c2c743b19bc200521d7c6bb002902ae05580ad190d03d6122825d01ea09d21d0c4c70029084e10990ba83173df483591f303150e6e1f8862f07dd0e3e4828643032e13e422c83f082cb0f14106816486a7093c3f5822a85270e2c252405d80ba47c2115c0730472022e045801483c308ac14980af03c10d161848f84813f027c1a28746868f3e8c0b5900480ff01fc1b942bba2de1da2142c0f108d5011e0238372845702ac056822a829b04ec1bb814c8247048c15d8018829b021c0a640998fd60262077c285068e03bc1a98efe86ff1ffc5c543798fd6093a109c2130fa2021c5da437187e200dc81440958cf202521b7c4df0bda187400c92350a990d9e40687ff16810d6e569880d15890d4e1a384151e1d0d1e14280ef083e104c78040ef884610840774285850a317c212841b21150cfe20b907c86633cec8bc85168657179c1b0820704161c54926431f8b7a19ba189cc8b050e334a182c74324610a761548073053a05f455f831f06260a8c14e827f06620cac0bf8ca5076a0c1497c8c9286570a7418f833106560c4c151827f200e05fc36a83051742324c36584b30bc215fa198c29d06560c4c13f833102fe2a8a198ce290d3202941c280870662325497c88bb069a329a198c087076a4be457e432b863e0c4c15182a9053a30a40528e291856308c37b84b30dae05f45ec859b017a0cac7e88c21098645f2195c0a50fd230aa18fc7ff06250c5e47f8b1886270a741548b04860b2e840438c28845b0ec4055822d25a1051e14e818d07720a7421f81470286052400c8dab089a1a641b6835b048e1c1c04183db089a1a640a18145030638a419f81eb06060bb4388870b1c810bb61768b868607131c39a42ed96d22cb45698ab70d8e3392060c0c10afa0db41ad844d0d323562174d01500290b961c682a725c50b7e134833705b3017c12e42cf8c7218fc39a42cd8d1a1b8c05341b1a48a06c40fd42cb888e4632156c0ab076249c495f83788023004415642c780222b42160c01115d50a4e0088be484f30044581427580222dc2134c011167909760088b1684af00445bc425380222caa127c011170909160088ab4847300445c1423180222d32115c011191d08760088b6683c3004460241bd870a252a0d5c0af06f106960d5844e830f061c0d241ab8ace14aa0d2cbb10fd62eca0c3c7f710062f5a0bac77926050596310836f04f1056e3e087c300950056008801482970f1c926413788fa245208bcee920aa03447a4410f923e19ca064c0c9019a03547654103815a05a202fc01100bd03fe0088cc680d3154c0344073802201ca072c0ab039502660088d2a81232ae40a88b7480ef2e6c22d816480530a4c1468aec804f1b8405780ab18110046008807702e900460148091101e01dc0088099004e00a45f5409982be366403bc029004e0f3401480770123009c16c4077804e004403b802901224a8c3128f7d0016091434c80e515824054428831716220eb408c85a70aae1922048c027068d01de8fc8011804e370c008402780ee009c12e407780ee009c1724077804e026407f81790f523df434c90150206002c0de84bb02b601dc1bf832f01220a840a091af1a660c5a07fc027013240540de85a70976040c0ad807701220bb4087883911f617e447a82df0b86427c34c8e5f0be5027e19883de80ef009c1728077004e094a03bc099013e08e41ea82cd0e9201dc01383ba813f026404f8027022e05e408180fe822f0e4423082a9004e028c08182ed037a04ec1c087d1021e211408b87f515e1045e3c28283040a36547ac8225235e2ca207fc1bd0f5212ec2d3811711ea150205bcdab1081027e80a8099804e0f42045c2e3202a062a023c31f0d3d009e01380470be210bc1608d99008f011c2f78179004e022c2c185df0e2e040c1b382df059e0264118807715d1026640583d2808f009c2e6808b23f2011c0a5809e808f011c04c91f8808f009c2e6804723f6022c04fc02710162cb40e1809f179a0c4c326907319ca171c36a885701fe1ca204fc6250015011e01385cd013e009c40591f916d2009c8089207011638647be863d05860ef410b83910f7e17c425880ad016e1a047f18047087a1d4c3e59226816f38647be863d2022085c3df823b0d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x132403a4089823202245978af510422b72159c0ab208d01d62b2807484ef1cec13b42a78cca065a11ac235227d05ce2f28173102502ae25680aa852712fc055428f884202aa13ec559015509c62a880aa84db10740554261883602aa12cc4190155090620b80aa84631054055422d882602aa111c4250155088621180aa843f107c05542178cea02aa091c3c102450856141822c835b187c0d640eb8a7203aa109c6390595083618f805e82eb17ac0ba41ff86c6085a00fc01f00bd07de09d825883e70a340f941dd82b61fe20ddc7eb19d506863fb88031a59063631c827a82e7179444e90290cd6102c002838e82af0284052866c829f0e5404d832b21b504fe09f814f1f1a0bfc7e0414f86020d1209fcf811f4104d63f9837e8253446413e87cc8237028484f866c822f06fc2b2856107d9042e103838d07720dca07fc5090b4103d624e80aa819b012414740c980522cfa05fc1170236327205ac65d0b7a18d42fd85670d0a1c643e6892b09ee4a6a04cd10902524bac78f403da512102a017c63f231d00961fc80aa8033121c00c401b8d6e006c2c94019803202ac262829f027d006e0ad8d1480330f140a28411004a02d400c80ef0f3e131c0be834302ae032400d84090f0a15ac0bd84fd005e164c380829a805f1ba433c929c803703bc00c84c702fa0f141a1814502ae17a414f8025016a10440178241019a07d40f5867f0cf2056c38080f5003600f404c80bf01fe3ce41108f6881ff087c111902c813312b4572403d9dfa416c0678f628037051407785e90032131c0be83c5019a19e433f815b004a0a7c1a180c90ac200bc20880f507e6006c0ab870103d6077c0fa82c304a200f4000809906ea068442e86f90e5641040678f4281eb23942c940999dca3bb4760872b043e0e0c434403d803203bc263817d078a03342088025053e0d0c98680b5048205140ab81df03ea143420b817d0f3e09440b5803d01321cac32d886f117a12b4202409981323b82066c3c50822009405a829f01de00640be8343028a0334138826d05b648ec0fd40cd853e03bc2638732819303bc2f48de08033006401280a9078a0514077879f02fa1b340ab930d02f61b6c25680c915721fac55d40c980e20cd459780c915b901c60388b4081930a3487140b3872e15bc369810b002203d47f640198032009405a80cc813302643f58803168502665a0828d0fee319a00cc0c9053e00940b980ff02f6026400c8212813302d420882408033026406a811b1cb2006204ccd5f1dea034c75e8019816602d420883c5028a00cc94a870100320c8c27084dd09c6026431c830c81ff370c07f411b81aa033c7ad40ff853e03242088025029e084c08d878501fe420c06a8efa8237009405a829f019205cc208814f013218e40b580b3028a046c331815b026a0ffc2b784d907d64a54241836f0535046e31c805f078a19e40fb81351c2a462c1ff9107023618820a7c0b522ba44e40ff40c9898e03ba04cc58b067e063483a4025804a1044064817d202a0a846e1822b0cda053c07f8785013210442b686d08193009420883c5028a0a7c06482df0d9a055c0dd40c9804a104414f83c5028a03241a1815700be06ee2f484c702f605dc3d18133013a0aea064c02508220a7c0a783c5037617a426381770d1203220ddc22b0f8a06ea012c29f0049059659b87f716d904a606580c71d7900961e285ed04c603bc263820d02521044130814503ba1da4012867f02ca056c26f929483bb0f141318129019b104491d40c583ba031406680d31e3d077682a8f49018e0d1a064c0c9042503be6e18352804b131c07780250a520772109d0551dd2105c82941bf889e03bc055407d828a168403e81768367022c03941998a4215ec28f415d872a05720c6c423082e41da083c5e509b2384c1be40ab820e08c40be80aa829b0e1404392710a1615c417b8872815708c456380ab161e0534555821502a22d240c68b53014a2d446dc80831d4e2b8418d8677014a00543cf84c70932054c1be82b3065e19b485c8b20831b00543f98b4f202a0662055c0ab042a06340a68aab002a2d245e18dd115c106360558ac7029a2aac10a8b5121ba03c41c58231031a2c8415a833b0fd621e433b8b52831b2d443f5814d155608545a88db9010608c45a98b49200e374437f8ae116961ffc5a7826f054e06ca055c8ff16a206340ea833b056a0e2c10a814d155643746dc80f1037e0a4c61e87570fd602ac0d482128157053455582151b72020c1188ac716a6179c33b9007081a1e743bd81e71ad20a6c30180ab1a0106360a68aab042a063407890dd11fe2d420c6c18d11fe2d4c0ccc7eb16a1063611885b90bce19dc803831320520df42b084d90ee61d7c3468199102a40cc05e929b031a0f64680859915f10d060c683d91eba35740618d00862719dc1c592310eae0ae41a082ee842b08c40be8ac7108a43341898845219a0854587837b169640445908ce5168d0dee1c58f1925a22c842248af8842b08c41bd8b51014a2d4c10a87f3169d0dee10a831b8ffe2d3a189c31b158d08561188215062617942b083b086270c4c3e28231108a4334336817d158e4b4457c879f06372d4c02c8b46842b0c4c11882c3109223741e68215029a2aac2db8b4916961d448724215842a404418987eb16a50c4e1748b50842b) (ReplayFast.packedGroup 6 0x2b4c5b4808100b22bb44298855010e20e444b8db91ba22e1c5b980411c521d7434c8b190e0a0534596819f160900e6039817d00e605fc55b8075014a2e1c2db87b70cee1dac80386d5002a179c0298b7b027625c4569808100c21774576877510423a9c582884510921e74866911f11c623745b480570c4e40fc0b1834b022a03d441685670a9e2dcc26b80670e9601a428c873908aa115c079803880a701cc042807302fe2adc3eb80b100a6042c56980f115da03340de405380a62dcc049807302fe2adc2d880b115a602045769271019b211486680571a1102c60be8072812701cc042c075202205f4030c073014a05fc55b8081010a2bb2029c0730bca00542dd856107c6136481483e90162024c03a8061200e19dc11b87570c0a014c3ce910502fa4a6c23e8153017a34041978340816300d403990290eba0182049c01500e6041c0494085810e0bb2030c0732052158400a83e30bca021431d80610816041c1a44085802a01cc1f49029020e474a024c049019a2bda040c10b0bce00540c083bd200e19dc1c68665010a043441685670aca055c058893b0bce1efc2dd85a120a21d041f280ed010102c600a85e7105a15942b3854f098619dc3b5838d077a0a8c1ed8111156e02c41e9833b16310436042810b0302401c33b86650fae49b401040858216060480386770cca0e343eb80150532021401086990c1e113425c408583020a64282810b0cee179c00a8bc3098620b42b2810d028e021418c8fb901060444176410d840e0e3433b87bf02de0c54182410b802a2f0c073c07501271fcc3f58b8680af1ff45694035970e200c59f4021802a01d40108035126a060201acdeb0eea1dec80883c30bce1efc0a18d310732026c02b84c7065622c41268671006a0434237850680af16ec302829b0ad5008603a80150bce16ec0498021030234c41cc809b017a054c02b8605006e140430487ad04920a941954057802a026c1cc8075098e180c0a7832b0686092c12681e71a01008603a83bd071a44841ec8075200e19dc332838d0126005401084c708fa015a010c0750cee0e3480383bd0bce00542dd87bf0c0a039c123894904920db401083d1012a03ee3a0929481cf01d433b80150b76179c30280e717a2401c1de81eb03d2074c1e880bd00423cec07d80650271024e03a801517861efc1e3879f0296081c32381810a0a0a641c6910d048e020c176810f0c06044408582331b2238840494111889a1c443878e38821f443428291250dde3f6c0a585e70b761814238838d0126219c0a381dc81b3043c06c88f3159a2b540c28ac081b30eb408c80d8821f2a9c5938b2f030a2c2a06ccead26a6214c5738ab1251e2dd2058cb2d15a62dec1b48b7280bb01743d58d86815341843e3905e808f05141cf804680eb02c4018810f02ce2b5c5b68075022202c45a1824f02f62aec0548015101a2f0c5c48af1098e0a34043904701b215d42b885b110662ddc88f837d092e00945bf407581622d0c09a816715ae093c0bd8abb0bd201d400a411182ce2b5c127817b157617a400a811116da12cc5c48075a61a01d46f0879b104e2c745bf854f0e920eca088c0ab16d9043e087828b1711043e08781110415043e127816715ae17a4058801502f62aec1458b891bc2043c413856516ee2dfc0b08b1d02434c34018410f849e059c56b85e9002a0a2c5c48de116da02ac08780af16120f140bb8e1102420a7c055824f002a131c0b38ad70162415482d802516fe04ac018930d068504860b38ad7078a0a2c5c480b11686093c00a827f051a2bc409082070d7e0f4400c81d704e5043e127801505162e2426380b11686043c7d3828d15e22f0c018410f849e00541458b89098e3edc0b38ad702f62aec0588b43054a07c414f8af1161212ac0438427021d0a2e058880d1685059e0b38af101622d0c0af824f002a2f0c5c5880717120a2c15280fd0d7e131c86f83d10cba2e7c80e428b816206020b3c167041702c4018416796da02c45a183a725be43344568dd7022204d64068b88822302c45a18015261a0cdc58e40b1802a2db40588af1063e2b5c09a8b8b202a04445c4413596da04d418f8ad70bc22c240588af1049e05fc55d85b7011b0234938413581622bc45b6813517120c7c0888ad6826b093c0bf8abb01622bc45b68015054205f480a8ad7171617842db9271015a2114866816702c60b9c089853c8163093c26980b1053204d41c68207048e066c8868083049e05fc55d801517862e2c1c48b6d0bc202b46dc884510921414866888f065e059c1a582e708be0c6c16a8b1c81630a8c5b6831f15ae17845848135002a093c5e18b8b071a05fc55d848b10a620e46dc80830496082c05884c721be0b4c18140b18dee2e245848b6d0162057c36c80bd05163eba09ac0150d7e2e245b6831f15ae00540888af1178604d2088c24f02fe2aec1c284b3015a021c14882b725f222ec5c5834d106a0444714431f82fa093a18dc01517862e2c22f874d16390c4e0438aa8861b12342478fbc860301c426542ff8dc6181a064c38d08c101c62628014806300c40384029819200a41488ade85ef0b3c6d4420d813600520e4c1c904190b7e04b86e30a250b6e16d8eed04c2416a16dc22d051e3baa165c5e517350a9e34582a6857700141f942b59e2a42a4120909a80eb)) (q (ReplayFast.packedGroup 6 0x6262b38010830b159400841838b7200420bfc5e7002105f62f4801082f705f40084179898e00420bac4c3002105ce302801082df180400841698bfe00420b3c5fd0021058e2df8010829f16f4008414d8b7600420a5c011002a1bf43b087f30d821abc04b8074828f17ec0084141838a2cea09ec37d002104e60128b3682230f1c088413585f6226a086c61107e5022e3018010810b05fc00840778cf20ea2039c2db1dde090482e40699dda418c11182db2492419202fc45d052900460398011058e08ac045807706f1004600a8073026a0044086826b047201a40af801500be0b04039813510e20aa40428183077a026c5ea869a80bf04d400a80730022043413582390f6e04f41c3821d015a200c13480852022230402f907304a609e412e86d5075a0a0c7f34135826a0de411c413582be00542578072824b18e48824115a0de48ba07ec1110c720f1c88280fd0fc1044631c84a2821f0f2400f410d8742190476e80110b8a050c180846f047e0212083cfff033103fe2c981cd0055004608380210456017c3e285eb020e400c8a5826f002a0aa43698011061603fc05e83970ade07847ee4107831203fe045807681fb197419c407f80fe03fa07ac7bf0bde1682079c17b02f206cc134823900ee1fc403a40f18b76245a013c02710061eea077c437060d03b613d850701631844058800d0815036e3e38c5681b33c441209092819b4c3413592e50f361aec2a3825a8193192c57b40b38166032412c826d1e2103267818223212502ce78990b104c2426203fc07f0b4102c630983e908b902be11a87e4813f1fdc69b409186262b7a044c08900ef01cc2f787bf028a0054048807700be024400a809f0bde05e4154900301660c2c137409f80d20172048c05d004201a6401826880bb017458d8239002a2dac034803502fa01343cf8b4102f62c1c0538377066e0e9414380af0daa0f3c45688af223e20e404885610ace03d45be4069811208e202ec0b1047203245ba856700d22bbc04f802116820a340bd8ab9010e2df400a83672502029c01a805d098e1e7c5b58b0701560094057905b1ec63f0c6d59266819308e40bd8ab9013e00845a0806915de3744422887b06ce029c01a86d50f3e2dac58383a5035502c604f8021047200540268760813f01a4577823902f62ae43df8145002a0b24597817d16820cd40ce88af107237440de8b7501e2158409283e302e501a611c8069006a02260be836680d3005403492810ef21dcc30782c9047205ec1e4814511820134438805b002615842b285330d36098c23c832902120a9433f81b1105d01a61c982390bde0f240a2801500422df45a083672502029c01a82350daa1bac26386bf04062dac58380af074a0a1c12f888311960bf407a406180420166562835b002a25ec02bc80315a9008600a808502fe01840be82a9202a01640ab879f02a601a45658a9f15aa2afc2db8021157a015c14182b2804300540be87d7004101a60308015010a01640be879f02a6401c36a8157202a0aa40348015010a018402c804d02ae179c154809f00ae15ac04483e905bd02260308059010a0aa400a8157013e015c4e4817d0f3e02f40a99015098e05fc09883ab0112214c7c38f891f0620e401280d31b722aba02bc0150b76131c02b804d0a9e19dc3b590070dce1b8c3cf83bd0bce40540be817f07960c2c41382df0096077406c927f0716337204fc01502fa1f5c15480218d7e068c0104069802a1e7c2f387d700d21afc010830b104e0b7c5ba81cb165d016600a8061202a01d404f80b10cda1db40648d4300b22c1c42a88970202067c58d8705165d03263f58074816301d400a8061202a086c042409f80ea018400a8081a02a0642030c08500c200d40408075014a024e3ff8b6a81031fcc01a4061810a05f401a817f012601840408aef014a014a030c08502fa024c01a80610bb2014c14884b302fe02948038ab915aa1b54043870c81271ffc01a408580e6024c11c80b104f20de416c87bf010a0b04102809f04a6024c11c83870f6e087412b801505860abc3a6833320860b1c0a281790bde4a04053824523ca474c373813b036a1e1c11282750e82222c2e085a1050a0b5a058c09f04a6087412b80ef058e017c081825c813f024c11c8085043a01cc154809f04f20de46e181410305027e1608205050602bc0a08073002a09140c180870b6e411c06d84a101561a64185873105fe0de2049c015202a01ca042c015010a08e42e3821900e5021603980c9002a01cc1bc808504f2094c3e2821d04ae005402f80af04ba05a43a681b9058e00942b6827d250208042689094810b03f46e1818280d32b54583821515dd01860ab805280af110493d40538fe601d201cc7ff15a900d601c8b3f00e600545b480570bd2014c03a803507922f0c926913f1306007c576876b0daa2adc58c8029010e0cdc0f98b7300c2027c596823b160a02bc25540618942216c055405796d22b4c02b805300722cfc039801500ea00d45e18aed20222cb419a81c7160a0f1c0ba90d502961bb4107898307ba24ac58c891d156d015e5698b6900722dec0298075006a015c59686ff03860c5c5b94057802a01cc01c803517862bb42f38b3f0786144c4c1801f0daa2adc58c826507a608ec58240538fde00e601c805316f601cc0bf8ab70162) (q (ReplayFast.packedGroup 6 0x1a7c025926707ca1c1a032c0710e5a1b9c371817f0f7e019403f814501e64a0417e80a301f6204203fc0710e6a01fc7be8d5280ff01c43968735038e02f4032810d030a055c154817f002a054c0308181148e056404d921d00fe0d0c09880af0fbe051c7c681190271051e3b88139963e200c597407f8f7e0c540de401d878606140bf817702d208a4828801c80cb01c439a810d05521cb437181c703b207bc03f80f3017a00540798163030a004421583e5012e0d0c098806502b901fe0388735054a0cbc086818502ae0aa439686e302fe075c08d807f029a12240c0845107ca025c08fc05d026e04e408f8803155104e64018b1e826f200c56f411f8b6e04ec3db8ea70746211459b80671671046e038873505521cb437386e3031606040cb928080ff01c439a82a5021a0614154872d0dce1b8c0bf81d7038e1efc08d83c3037a0cf4188839f0f0241440c0814502d201fa08dc185055205fc0eb81690302291c94091e503ba073c1fa410d809a0052070c1af01c207f207ec6bf002903c607880fd1ec6098476040fd851e08b475f40f19eda3d941208ec281df053424440ed856a03b413682311e1903b67828221211d039e1aa81d281bf072411a40d982fa05da017c1ef005e1cd206bc1690b41034e0ce818502e503460e98030819702ac03940c3810a00c205cc0b91e520fba05ccf29234e02e444d801081670aa410040b188e63162005c00b179d00fe0bf80ae80770d0c3bb8094803b1efc28985a125360d441f28096802f1fdc03a40038166000c00b80b1003a327c019824101a1000e0588017007e00743ec814d193e00cc2448459006e1824059908d00023dc47f480cf0186419c7e781db1e5211e4825816b04a21cac80b8869229e217c00186330cbe065c856401d807e02cc01d824104c2428c0c181910236009400e84ff0316200c5b5403b802e00fc05880b3211a0a3c06c8e750076051c06580d181a23da2065c03323ce0b4464f40b3802a005c781803f1e1608b406c80b10166062c11a920909fe13349448ec70022275c06380d31da20b8477840b3807e3c2c00a801701623c0c11680d91ae600ec0598033193e13d40a39294816700fc78580ab002a005c0588f03045a036476392d7018e034c7688ef10166327c0c8802104ae01cc3908d7d227d02ce794847902f6099c0e68072816300fc00b80b11e063c2c1188f12816302c41108241213102c6853826d211900fe00b803f011602ca01fc03b02de059c00a8179007e03f40dc80e6807f18e40bc846f0eca095c30d8259025100f600a81790ec1008e0108760803b046c0108138802f0054011803f007a02c489c904f0076037c7088f3b2036000c184801710d221b442f91e9019614340ce85250322218494a86091fde3de481d8703003a189c30881a708160b0c06b40cb81be022c853865101963f7a06fd139209e053401d90b1051e429c23780ed0006037c40b811b0a2a406a06fc03b0a1a06742d0853720360c2400b886d23d221843c88fef22be42da058c015004600fc01d924922ba001464f822b08de04f2027c83f033a02c410c8007000a102c318861107da13e4105403f9d3618e40c7403d80463c4c31c8661007a353c1f8403d829a18e46b9803b249245740ce800507e60644115846f02e5008e01d803f1ae6008c788821f1e1600f478b915f1daa013c0a6846f01da44e40018ee701be14340ce85a10a6e269476d404f8c86013c1f88007000a20fc31880f081db053423780ee81bf046c40b85151db500f601187a71e21008e06f8191139e037c0c886091dbe18b42988edb0a5e000c292819d1ae600ec94a8ec72272008c773801710d2217c0d382c30f1e3c5c904803c81bf068427f81bb1e2d02c60768fc8807f0884111803f214602c441f865108fa3f640618f748163088c110803f21463a4401d819d01be060c26c85a108de02c43ee40df939e44e482681371eea06742868e910076053423785a1086e14dc00190190612005c43691e910c2030c7f58fd9006e043417a403f8442022c0e0850d032214bc29886090006405c0008fb1227200fc316904b0612005c434886d10be47a40d38861023e0b0c7f480df0c55070604581a109fe42b40ddcf3b0381068620484070c220aea039c1a1037633a2034c07300d104b65d183250259027e401809e84bb04f4924425b8cba1d9212cc7bd09f21f3212bc0fd061d094e0a7911883f30cbc0fc424f849a04f441f424d8fb20fb431483ef0c22353c0df4249804200c2088c17f022107f60d7863903f909160ce85390d4e0bc4295918b029305340a490f284733c9c7e980d11da503c60ce84f8802303c40084235a23a0042119c2df002108ae1658010816b02d40084225910a004204bc097002108764168010822f045c008415782ae004210dc3b5002108661cd801084170dc4008420786620042102c32b0021080e4c1801084030c0c00841eb932200420d2c1a50021068e0d1801083d3145c00841e7939200420f1c8d7002107863c4801083af209c00841d3a49a00420e6d1250021072e4928010838f1e7c008404d809a0042071c0e3002101060208010838b40f400841c39bc200420decdeb002106e67148010836b20c400841b383c60042052c0a5002106c68038010835723cc008419d8bca00420c8c5610021) (ReplayFast.packedGroup 6 0xfc19782a900ca05ec00a9015165e2b545ba8ab90666178c2d88b1b02022c1c0468aef03520b9201fc32f02f60aa41db83db071a0e4456a8b7515722bbc2f1819f0b62023458340178fd6007c0118063027a005c3d887a51682005459c930d05c62c343b18aa902a2212446e84f08047014c01a401f807e00d40298021004600fc00f8335101a2cb200fc0230d9a013400f83c711fe043c01f835b16762ce457b80e5163d008e0118021078601341018180804700fc03b810f004501de0a2802102fe144c0de877b07861efc01f87b10f5e01340d98203014201dc19b8015005200d40488aa9029605540c58b39032608ec34882ab07c60a543b2906880ef008401f8b19101a2c32026c023007f008403b87af0f4a1ec401f804d0f32031c03f8011004a2cec58f80d3158a050408c810681a747948c28011004a018c05386db03ce09dc055908e818f0044012817f03ce031c03892212135031e0bf8639046501de01f8249009b01340dc8041014a0a9c8eb8080809b0054031930d0d761e6c366804d00220654071404d8e76018c21d91d70e5900fe03187b10f321ebc197804d029e008400a930d0d761e6c17192e50d9a00fc1ab8355064e01d43dc87f715522cec58685db03ee2ce40638025117213fc03b9090809b0084069801500620134008856a81a7008400a87990f5e00c40bf80110fc206f402686e3004a1b3410384fd012a4272063c683031242ca061c4310069009600a809d004a0072043c175010d02be0bd81d523ed027605090150cd9026e35d8030810f0534069408180c610e203ec66102fe00441e48fe505ea05da039c12504b607a200ec08100ea021c03e82a900e6018c00e81b10ad6025e167826e810f01f4031813d004101f659b801500c601f44018b6b05c609ac0da930d155e2d8c57281f3162501f6040807480db01f40364081810205ec04b4081810e00540408180812f1fdc59b4087802a0b8c3eb80c280e700540398063029a034c010807300220592039c073033a01ee0e1801480ef018c0f5817d03020b8c1ce83d7031a0bdc0e24073804201c40be818102fe0054171807280e3018c0b981c303060932032c36106b1018e0bc801480ab093c0df40478042042c35986c5046d00fe0a780e7223100ae1718030802300fc00e8071008e01540158343002205fc03240618d6e005202acf9f01a500ae008802b0e3a07a40bf8513054a011c01f801d03ae46140c08055038e018202ace19251210b2015c683007e004402a80fd005501560e3817f00e201540c290110436018a02ac68300e201dc3998047007e0074008817f03ae071c07b807b00aa48dc12181a5019a026a03dc683007e00440de86e50eea03fc00a406789223ed2025c48d09263eda023c0110c7e05fc0eb9281008e03ac00880a70dc605143df82330d1a04cc47340478022029c37386e307924a040a2803f003a05fc0eb81c70f7e05dc23c804700961d044734047814e1c6414483c9250203cc0a281c702fe1efc35a86b9073e01ec1b9804706220c74015403f802205fc01f80658c7e08ca01fc08702fe075c008806504224a0405387190dce04340c2828901e6051400e81c70f7e016c8f28787007e1d040a685a102ae114408f806703f1021e0bf801100ca4a0405386e70dc604340c283c9028a1afc1c98623015e1d04104806c80cb04340c2801d002205fc0eb81c7002a1adc35f86bb046601860ab806107564334456806503da01fe401892280cb0ac40328dd703d9019609b8aee807f05fc1198737086646ec3c381e8803b005401081850099004634181c700e20434032803f002202f400e844501310076038872d0e6a071c00880bd007e04340c2815705521b9c37186d5002a054c030814d09120f940c08097009604c436682b9072a0a9416e80fb0fbe4cea008c06500e21cd4086818502ae0aa439686e70dc605fc0eb81c7028a03cc94083c9002205dc00e8169045211e43c391e502121cec0ee818b08a201fc366891305e2019e0cd815f00ba1b6c043806715ba0cd456f408783560cd455340678f6e04ec04385b71d4e2114425806710ee2ce41408afe80ff01c4396817f00221b8c0868169250205143738185038e075c39a801d23ca077422887870e76062c07981570552047c03882a50e6900460388735054a0042036c14502fe1efc22e80d6802305ac038873505524a040bf81d701d604340c280f3028a00fc0ab816901ea1144008806d024e046c5f7807e802300540bf81d7250203ac0a2810d079205a407a845100e21cd415481c706421cb40c2803f00ca055c37386e30022033412a83e70246111403fc07f00e202743d287af1ef6031c854409d81e605fc0eb811e80ff00fc032807104721e943d08fba807f01c439a872d02fe075c3df803f00fe354c6d580a32502499c1f38d87013a03ac0a4407f80e21cd415481c7007e1cb46aa8065021a061437386e30daa05fc0eb81631efa03cc05e920f02b201fc4088615012e04c404d82b910f20bac0e88027027e03ee0ab806115ea085456e409b817a1b4c36680271f761e847df407f838e02f40bf87bf09f634ec2d0905109ca06f4894874505de1b340138fbf0f1a3f0201fc20d00e21cd4154818100e21cd4117823d021a061439686e70dc605fc3df814525020f2491c803f0e86)))) (q (q (ReplayFast.packedGroup 6 0x19fc0098181001215ac01f800d01be005c000806305f20d0c36680230e32094c06b83550c3e137c06c8113002a001c0624017805600240098181000a005c33c80f900fa0bd40bb83550032003497280148033005c031825c802f00ac00480130302000404386671f1e20f46c38177078a0372000c2a90002004c0c0400d813e01fa000c02b0552000432980090ad6006400b8407040e10248bc80730c320034033835506ca006c35d805f0449006e1548030802f00ac00082a90012009414f80630fce488400d81ef03ca0ca400b802d05e245bc0bb83550782089436680cb20e9006e00c800105520024910802500c603b400d828900aa1e84845401b80020aa400480192442018c076800303161f1c02e8030803300ac00082a9001215ac0b486530cfe19e4393932902b6005427a85a108b224ac0184001805603cc1528001014636ac05b81c300c604f41548653053e343c0248c350066019a000c063027a0002004c02b00f500060158001003200ec00e80f30552194c14f800500c6007c0e18525012e038400480670156369424140198552194c14f8063009e093c3ec8c590f8603840334001802a0a7c154806300021c840f89329027a327c23c82f9004604843664001803a03cc154800500c600640c88609015600047b78f6304da3b0408a8043005e005c796879b05e2027c3b140198056070a000c01d015600ec07982a5000a018c0c88609000200249408289019a005c3bc8197000603b411380da80130a7c004800f8d761e6c986806725121bea004c2a9054a061c04f835c800f00ac01f86fb003204ac6664005801e139c64f800522ba00ac00784e70fb2001c2b581c2800f001c00984e7001e1f6464f8d0f00760254013818102d6084c031800903e21da2004c4e7001e1f640098c9f1a1e00ec04a8007004e0604095801b261a19e433f815b02da00dc0028009048a034200dc4e7001e1f640038c9f1a1e00ec04a802706861b3400d402780560014004817b004e070c057812f0a661b4c0964007801e139c6878c9f000a084c0318007055205ec05c8768800f139c00787d91a1e001c01dc06308b21aac07740078056004c0c084e7001e327c01b8d0f042618243ec867900c6025401d82b9000e0bac1788355032e1cf40bb854d08f215ac012809d053e016a003c4e7001e1f6401d930d193e00140038d0f0426018c0f8805701761da202bc1c7006100ee0078095002606042738d0f04261f64031805703e2077c1a183c1057a0cb401d856b004a027402dc0f100d209c40678efe80af00ac009818109ce003c64f801b0d9a0f0415e81771bee11e200dc4e7001e327c687821300c602fc04c829f08f1003e015801309ce006c08a86090c52010c1df802d22de0fcc44d806f1086184430980b3001e060400b808f01b21bec1e082f306861b340114055802a1aec065401b8026139c00d808100ce060462c80a70135006e00984e7003602c4348806d011a19a4154829f0df6060402b805a80370154273801b011a0a7c032401b805615ac0b4860911361c7462c80050182440400d406580aa004c273808d0552194c019818080ab00ac0318054806700ac03181690ad601ac03286fb0c264a6c1f683f3006603a2032c61100ca0fcc01980ee80d705a4035928080db00ac273860903f61c7414f801312b2060403185970b121674348847502e615ac07080e507924a04373853300da018c1e4800304aa033407687c700b90396273860912b207ec14f86910e3a1bec657861101ae00c2070c667012e1bea017c1f5005d02be15480ae81bb018c31b40798fe601e206bc14f0251008e031802281a7018c08240c7838e0442013c02706bd025e0c282be8123018c398408d80c61cd2043c0630e6501e600e8b6880e300745e2405780560044808823300e215ac1f48014804f00ac03181eb09fe0102009c085002a0b8c0188085038e005417180f302a602f400e80272022023416280dd0156004c041807900ae2b1203cc5e105620daa009c02b002a018c3df814302c6021404380f3038e054c05e801d004e404404681cb0b9e11640558013002a0b8c0318fb700f206b47e980950f423f32046c0630d9a0d0c0558fb6810f018c09e8027803a02ac00a82e3010a00c4012808501e6018c0e381e7017a009c7e1407f99e21fac677402b833a008401540778522229a015c07702fa05fc00a802b030101e629681cb0da501de0bf80c280ab070c02a4073902e194406c406780c61cb2032c6110cba199c08b404d810e0052025c91120560362024c59d0b3e165c94a8d3b006601e2011c01d004641d4025907e80470c340339078803f45749248005027a327a00bc02d2305004e0098017003e06740118191009a0124039404d8f5e1ec400f8017004604f40c881831d1608fc23780148093087400a40238026007c00b90110f321ebc01a80150ffe021c03980230d9a1d841078235178601241ee82ab20e1008e808832f014a02140d883bd165e2dd402e8ab90daa0ccc56a85b1163604041c58b0707b60ab41518aee8027005c00f801d2022008c36681b700c604f40e380110f4a1e643d7832f01560134079805b0792004c01f864301c1013601380bd1f9a3f543538fd2807f0b34940402380c60aa404b81b0802f01d400f802300c604f43f58017010a) (q (ReplayFast.packedGroup 4 0x30a00fc001008d0076000825a8037000401a4019800200a200bc0010249004e00082048023000489e400f80020aaa006c0010ded00260158172800f00ac0a681ff01c611ec2378258800b00ac0c481910f7a05141f59221026a062a001c02b09b2384c09e4001802a001400081a300061aec0108001002200c2002c00100220aa414f8015006200ac00081d70d0600443cd930d023a003a001c04d0003000c000801501a600240288063027a001c00280750fd62dd2004c0210005001e17480038006000404683af00560004001808d002e00240098181000a018c003800d004a15ac00a84f5069e00740558e6a801b018c09e803f0019001e000800300c20232001c02b001205a42a780130302194c031867f0cf2001c09e80250142000c00c801d0bb200c494080a71b0e1b8c3b581dd0daa044c228819911d2207c05584948033001c00486530002006400a4003800e002400981810ca600040b880150032012c0014019816a1aec04840038cfe005c0318007027a00940098181000200c494080a70dc609dc38c800300ba02a43e38f0501aa423a003c02b0cf219fc0ad8017001205a400981810ca60004002856b007e0034003816b0032006c30b87831a29006e01580d7031602441a89128803300ac35d879b0c1a035a003c679000a) (ReplayFast.packedGroup 3 0xe014801b0fe6000c03a86d50361000e013801b096600540108003015a17843f987ff00ea02948088b2f075a339403b885310ae2bbc41c881f0026007c1c682a30936092c1238575010606a447040038052021400d80290fe6000c0d88074800700543ff87f30052009c0158bd7001a06e4020839104a2004414e810114122e949448bab0206000c005402b8ffe00a40528ab88053006c4358367002a2f0c1ce87f3101a009c03a8adf03c60322013c01b004e00a4042880d166d00a6038880d0fe61ffc5d68bc9010a02945e340278036024c44880a500f201d2012c2972501001e00381e08003000402240238002))) (q (ReplayFast.packedGroup 2 0x6c00a8293042e002c001800d00264194002800f17860d9a002c015002e0014053856b04ce009200bc01106ce006a009c011002a006c00c8bc30111000e001801100b1002e001801b002e0074009800d22662b2c05e800a802700440638022802305ec00680030036029401c400d80a6006a005d1c3157d) (q (ReplayFast.packedGroup 1 0x16008803d0007000c0088005001206140508189003600340058017021e20345548b3902c22c32005c0f30005001600280150013053400440058022) (ReplayFast.packedGroup 0 0x54001808b000a000c0ba8001000e01d2000c0110001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34702 : (runProg 6 (evenMask 217) (s34702,get4 s34702 0) p34702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h98 h103
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34702 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u60 Z3276 60) 64),Z7329,(R u1 Z5 1)⟩,⟨(R u84 Z1041 84),Z4418,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1788,Z5283,Z1788,Z1788⟩,⟨(R u80 Z2476 80),Z6272,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z244,Z3540,Z7709,Z244⟩,⟨Z1203,Z4679,Z1203,Z1203⟩,⟨Z1966,Z5537,Z1966,Z1966⟩,⟨(R u84 Z2670 84),Z6610,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z502,Z3763,Z502,Z502⟩,⟨Z1369,(R (R Z4973 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u98 Z2177 98),(R Z5763 u103 103),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2843,Z6850,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4123,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2308 45),Z6030,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3046 u124 124),Z7055,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z7501,(R u1 Z38 1)⟩,⟨Z1108,Z4514,Z1108,Z1108⟩,⟨Z1836,Z5422,Z1836,Z1836⟩,⟨(R u113 Z2517 113),Z6418,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3591,Z7797,(R Z296 u72 72)⟩,⟨Z1236,(R (R Z4906 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2030,Z5580,Z2030,Z2030⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨(R Z537 u12 12),Z3854,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1406,(R (R Z4992 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2214,(R Z5823 u103 103),Z2214,Z2214⟩,⟨Z2873,Z6893,Z2873,Z2873⟩⟩,⟨⟨(R Z904 u20 20),Z4174,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,Z5113,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z6068,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7105,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,Z7570,(R u1 Z91 1)⟩,⟨Z1139,Z4550,Z1139,Z1139⟩,⟨(R u98 Z1857 98),Z5463,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2555 113),Z6470,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3656,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,(R (R Z4924 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u8 Z2050 8),Z5671,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2777,Z6723,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4051 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5010 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6959,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z959 u20 20),Z4235,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z5164,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6120,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7126,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z7657,(R u65 Z129 65)⟩,⟨Z1174,Z4607,Z1174,Z1174⟩,⟨Z1940,Z5501,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3715,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z4956 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z5724,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2810,Z6806,Z2810,Z2810⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4087 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,Z5994,Z2269,Z2269⟩,⟨(R Z2993 u124 124),Z6989,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4354,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),Z6186,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3258 u128 128),Z7160,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3280 64),Z7335,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4449,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5290 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2491 49),Z6288,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3547,Z7769,(R u8 Z262 8)⟩,⟨Z1210,Z4695,Z1210,Z1210⟩,⟨Z1974,Z5544,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3773,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1380,(R (R Z4978 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u98 Z2182 98),Z5779,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u64 Z2849 64),Z6857,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4143,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z6046,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),Z7060,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,Z7514,(R u65 Z63 65)⟩,⟨Z1116,(R Z4522 u103 103),Z1116,Z1116⟩,⟨(R u98 Z1845 98),Z5429,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3596,Z7805,Z300⟩,⟨(R u84 Z1245 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u8 Z2034 8),Z5601,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2762,Z6680,Z2762,Z2762⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨Z1410,(R (R Z4996 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2219,(R Z5830 u103 103),Z2219,Z2219⟩,⟨Z2882,Z6905,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z920 84),Z4186,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1557 29),Z5136,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),Z6076,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3067 60),Z7111,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7603,(R u1 Z101 1)⟩,⟨Z1144,(R Z4559 u103 103),Z1144,Z1144⟩,⟨Z1861,Z5475,Z1861,Z1861⟩,⟨Z2575,Z6478,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z359 8),Z3675,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1316,(R (R Z4928 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨Z2781,Z6736,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4063 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨Z2946,Z6971,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z968 84),Z4250,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1595 93),(R Z5171 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3500,Z7667,(R u8 Z148 8)⟩,⟨Z1186,(R Z4623 u103 103),Z1186,Z1186⟩,⟨Z1948,Z5511,Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z4960 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2152,(R Z5730 u103 103),Z2152,Z2152⟩,⟨Z2820,Z6818,Z2820,Z2820⟩⟩,⟨⟨Z750,(R (R Z4099 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1494 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6002,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z7004,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z1029 84),Z4367,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 Z1755 98),Z5233,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u109 Z2412 109),Z6212,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3263,Z7267,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3284 64),Z7364,(R u65 Z26 65)⟩,⟨Z1091,Z4466,Z1091,Z1091⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6370,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3570,Z7776,Z282⟩,⟨(R u8 Z1217 8),Z4707,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1987,(R Z5562 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6636,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3800,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1390,(R (R Z4982 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2197,(R Z5794 u103 103),Z2197,Z2197⟩,⟨(R u64 Z2855 64),Z6864,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4154,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),Z5068,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2319 109),Z6053,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3055 60),Z7087,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3366,Z7540,(R u65 Z67 65)⟩,⟨Z1125,Z4530,Z1125,Z1125⟩,⟨Z1849,Z5441,Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z6444,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z320,Z3616,Z7818,Z320⟩,⟨(R u29 Z1266 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u8 Z2039 8),(R Z5627 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2769,Z6684,Z2769,Z2769⟩⟩,⟨⟨(R Z561 u76 76),Z3877,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1414,(R (R Z5001 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2224,Z5843,Z2224,Z2224⟩,⟨(R Z2890 u128 128),Z6914,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z926,Z4203,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5146,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),Z6084,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7115,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7625,(R u65 Z115 65)⟩,⟨Z1148,Z4583,Z1148,Z1148⟩,⟨Z1871,(R Z5483 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3682,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1327,(R (R Z4932 u12 12) u76 76),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5701,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2785,Z6743,Z2785,Z2785⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4070 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,Z5968,Z2244,Z2244⟩,⟨Z2965,Z6976,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1016 84),Z4326,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1638 80),Z5183,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z6142,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),Z7148,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z194,Z3506,Z7676,Z194⟩,⟨Z1193,(R Z4643 u103 103),Z1193,Z1193⟩,⟨Z1954,Z5526,Z1954,Z1954⟩,⟨Z2626,Z6580,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨Z1357,(R (R Z4965 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2160 u34 34),Z5737,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z2834 u103 103),Z6824,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4105 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),Z6010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3009 60),Z7011,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z1033 84),Z4383,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5256,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2435,Z6228,Z2435,Z2435⟩,⟨(R u64 Z3268 64),Z7285,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3320,Z7378,(R (R u65 Z34 65) u97 97)⟩,⟨Z1101,Z4495,Z1101,Z1101⟩,⟨Z1826,Z5308,Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3579,Z7782,Z292⟩,⟨Z1229,Z4719,Z1229,Z1229⟩,⟨Z2000,Z5572,Z2000,Z2000⟩,⟨Z2734,Z6654,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3825,Z531,Z531⟩,⟨Z1395,(R (R Z4987 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨Z2867,Z6876,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4167,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5096,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6058,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7098,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3397,Z7544,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1133,Z4538,Z1133,Z1133⟩,⟨Z1853,Z5457,Z1853,Z1853⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6462,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,Z7835,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z5645,Z2044,Z2044⟩,⟨Z2773,Z6713,Z2773,Z2773⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5005 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2231,Z5853,Z2231,Z2231⟩,⟨Z2916,Z6950,Z2916,Z2916⟩⟩,⟨⟨Z953,(R Z4222 u103 103),Z953,Z953⟩,⟨(R u93 Z1581 93),Z5159,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6106,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7121,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7640,(R u65 Z125 65)⟩,⟨Z1167,Z4599,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6504,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3707,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1333,(R (R Z4952 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u109 Z2110 109),Z5718,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,Z6770,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4078 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),Z5982,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2989,Z6980,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4339 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1649 80),Z5208,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2393 45),Z6154,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3216 64),Z7153,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3533,Z7701,(R u65 Z227 65)⟩,⟨Z1198,Z4659,Z1198,Z1198⟩,⟨(R u98 Z1961 98),Z5531,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u84 Z2661 84),Z6592,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z481 u12 12),Z3758,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1362,(R (R Z4969 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u98 Z2170 98),Z5746,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2838 u103 103),Z6836,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4115 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1502 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6018,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3042,Z7022,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1037 84),Z4406,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1770,Z5271,Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6248,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3272 64),Z7323,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3277 60) 64),Z7330,(R u1 Z18 1)⟩,⟨Z1042,Z4426,Z1042,Z1042⟩,⟨Z1789,(R Z5286 u103 103),Z1789,Z1789⟩,⟨(R u80 Z2479 80),Z6274,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z247,Z3542,Z7710,Z247⟩,⟨(R u8 Z1204 8),Z4687,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u98 Z1967 98),Z5538,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u84 Z2673 84),Z6612,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z503,Z3764,Z503,Z503⟩,⟨Z1370,(R (R Z4974 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2178,Z5770,Z2178,Z2178⟩,⟨(R u64 Z2845 64),Z6851,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4130,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z7056,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z7503,(R u1 Z41 1)⟩,⟨Z1111,Z4515,Z1111,Z1111⟩,⟨Z1837,(R Z5423 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6420,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3593,Z7798,(R Z297 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2031,Z5583,Z2031,Z2031⟩,⟨Z2752,Z6674,Z2752,Z2752⟩⟩,⟨⟨Z550,Z3860,Z550,Z550⟩,⟨Z1407,(R (R Z4993 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2215,(R Z5824 u103 103),Z2215,Z2215⟩,⟨Z2876,Z6894,Z2876,Z2876⟩⟩,⟨⟨(R Z905 u20 20),Z4175,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),Z5122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,Z6070,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7107,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,Z7579,(R u1 Z92 1)⟩,⟨Z1140,Z4551,Z1140,Z1140⟩,⟨(R u98 Z1858 98),Z5464,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6472,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3671,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,(R (R Z4925 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨Z2778,Z6724,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4054 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5011 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6963,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4239,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5167 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),Z6122,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7137,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,Z7660,(R u65 Z130 65)⟩,⟨Z1180,Z4615,Z1180,Z1180⟩,⟨(R Z1945 u34 34),Z5502,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2605 113),Z6520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z4957 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2128 109),(R Z5726 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,Z6809,Z2815,Z2815⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,Z5996,Z2270,Z2270⟩,⟨(R Z2994 u124 124),Z7001,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1026 84),Z4355,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u98 Z1749 98),Z5229,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u45 Z2398 45),Z6192,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3259 u128 128),Z7165,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3281 60) 64),Z7341,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4450,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5293,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2493 49),Z6350,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3563,Z7770,(R u8 Z263 8)⟩,⟨(R u8 Z1211 8),Z4702,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1980,Z5547,Z1980,Z1980⟩,⟨(R u113 Z2708 113),Z6630,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3793,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1382,(R (R Z4979 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2185,Z5788,Z2185,Z2185⟩,⟨(R u64 Z2851 64),Z6858,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4146,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7061,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z7531,(R u65 Z64 65)⟩,⟨Z1119,(R Z4523 u103 103),Z1119,Z1119⟩,⟨(R u98 Z1846 98),Z5430,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3613,Z7806,(R u8 Z308 8)⟩,⟨(R Z1251 u72 72),(R (R Z4911 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨Z2763,Z6681,Z2763,Z2763⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨Z1411,(R (R Z4997 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2220,(R Z5831 u103 103),Z2220,Z2220⟩,⟨Z2885,Z6906,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z921 84),Z4187,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),Z5137,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3068 60),Z7112,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,Z7607,(R u1 Z102 1)⟩,⟨Z1145,Z4563,Z1145,Z1145⟩,⟨Z1862,Z5476,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6480,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3677,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1321,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5697,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2782,Z6737,Z2782,Z2782⟩⟩,⟨⟨Z671,(R (R Z4065 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R u60 Z2958 60),Z6973,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4251,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,Z5173,Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6136,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3202,Z7145,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3501,Z7670,(R (R Z165 u12 12) u20 20)⟩,⟨Z1187,(R Z4627 u103 103),Z1187,Z1187⟩,⟨(R Z1949 u34 34),Z5516,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2615 113),Z6572,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z4961 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2157 u34 34),(R Z5731 u103 103),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2822,Z6820,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4101 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6004,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2999,Z7007,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1030 84),Z4375,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1756 98),Z5236,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 Z2420 109),Z6214,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7273,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z7368,(R u65 Z28 65)⟩,⟨Z1095,Z4467,Z1095,Z1095⟩,⟨Z1823,Z5303,Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6372,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3572,Z7777,Z283⟩,⟨(R u8 Z1221 8),Z4714,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1996,(R Z5564 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6640,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨Z1391,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1391,Z1391⟩,⟨Z2198,(R Z5795 u103 103),Z2198,Z2198⟩,⟨(R u64 Z2857 64),Z6869,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4155,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5092,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z6054,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3056 60),Z7088,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3392,Z7541,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1127,Z4531,Z1127,Z1127⟩,⟨Z1850,Z5445,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6452,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3617,Z7821,Z340⟩,⟨(R u29 Z1267 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2040 8),Z5633,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R Z562 u76 76),Z3879,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1417 60),(R (R Z5002 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,Z5845,Z2225,Z2225⟩,⟨(R Z2891 u128 128),Z6920,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z927,Z4211,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5147,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6088,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3072 60),Z7116,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7634,(R u65 Z116 65)⟩,⟨Z1154,Z4587,Z1154,Z1154⟩,⟨(R u45 Z1873 45),(R Z5486 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),Z6488,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3684,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1328,(R (R Z4933 u12 12) u76 76),Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5713,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2786,Z6745,Z2786,Z2786⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4071 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2245 60),Z5974,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2978,Z6977,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1017 84),Z4327,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1640 80),Z5185,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2384 45),Z6144,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3208 u128 128),Z7149,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z218,Z3527,Z7680,Z218⟩,⟨Z1195,(R Z4647 u103 103),Z1195,Z1195⟩,⟨(R u98 Z1956 98),Z5527,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2628,Z6582,Z2628,Z2628⟩⟩,⟨⟨Z477,Z3738,Z477,Z477⟩,⟨Z1358,(R (R Z4966 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2162 u34 34),Z5742,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2835,Z6830,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4106 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,Z7016,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4391 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5260 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u64 Z2441 64),Z6242,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7312,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z7383,Z35⟩,⟨Z1102,Z4499,Z1102,Z1102⟩,⟨Z1827,Z5309,Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3585,Z7784,Z293⟩,⟨Z1231,Z4730,Z1231,Z1231⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,⟨Z2743,Z6656,Z2743,Z2743⟩⟩,⟨⟨(R Z533 u12 12),Z3830,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1396,(R (R Z4989 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2211,Z5807,Z2211,Z2211⟩,⟨Z2869,Z6887,Z2869,Z2869⟩⟩,⟨⟨Z883,Z4169,Z883,Z883⟩,⟨(R u93 Z1535 93),Z5097,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z6059,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3060 60),Z7099,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z7552,Z88⟩,⟨Z1134,Z4539,Z1134,Z1134⟩,⟨Z1854,Z5458,Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6464,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3647,Z7844,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2045 8),Z5646,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2774,Z6719,Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z5006 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2232,Z5855,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6951,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z954,(R Z4223 u103 103),Z954,Z954⟩,⟨(R u93 Z1582 93),Z5160,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z6108,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7122,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7652,(R u65 Z126 65)⟩,⟨Z1169,Z4602,Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z5495,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6508,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3708,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1335,(R (R Z4953 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z5719,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,Z6774,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4079 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2254 60),Z5984,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2990,Z6984,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1022 84),Z4347,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1654 u128 128),Z5213,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2394 45),Z6156,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7154,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3536,Z7705,(R u65 Z232 65)⟩,⟨Z1199,Z4667,Z1199,Z1199⟩,⟨(R u98 Z1962 98),Z5532,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u84 Z2664 84),Z6596,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3759,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1363,(R (R Z4970 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u98 Z2171 98),Z5748,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2839 u103 103),Z6837,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4118 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1503 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z6020,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,Z7024,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1038 84),Z4407,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,Z5273,Z1782,Z1782⟩,⟨(R u80 Z2468 80),Z6252,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3273 64),Z7324,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3278 64),Z7332,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z4427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1791,(R Z5287 u103 103),Z1791,Z1791⟩,⟨(R Z2482 u128 128),Z6280,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z249 8),Z3543,Z7715,(R u8 Z249 8)⟩,⟨Z1205,Z4691,Z1205,Z1205⟩,⟨(R u98 Z1968 98),Z5540,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2675 u124 124),Z6616,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z504,Z3765,Z504,Z504⟩,⟨Z1374,(R (R Z4975 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u98 Z2179 98),Z5772,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2846,Z6853,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4134,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z7057,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z7504,(R u1 Z43 1)⟩,⟨Z1112,Z4518,Z1112,Z1112⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6424,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z298,Z3594,Z7801,Z298⟩,⟨(R u84 Z1240 84),(R (R Z4908 u12 12) u76 76),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨Z1408,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1408,Z1408⟩,⟨Z2217,(R Z5827 u103 103),Z2217,Z2217⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨(R Z906 u20 20),Z4182,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5126,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7109,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,Z7597,(R u1 Z99 1)⟩,⟨Z1142,Z4555,Z1142,Z1142⟩,⟨(R u98 Z1859 98),Z5469,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2557 113),Z6474,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3672,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1309,(R (R Z4926 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2068,(R Z5682 u103 103),Z2068,Z2068⟩,⟨Z2779,Z6725,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4055 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6964,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z962,Z4246,Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z5168 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6124,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3158,Z7138,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z7661,Z139⟩,⟨Z1181,Z4618,Z1181,Z1181⟩,⟨(R Z1946 u34 34),Z5504,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1348,Z1348⟩,⟨(R Z2133 u97 97),(R Z5727 u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2817,Z6810,Z2817,Z2817⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4094 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z5998,Z2273,Z2273⟩,⟨(R Z2995 u124 124),Z7002,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u84 Z1027 84),Z4362,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u98 Z1750 98),Z5230,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u109 Z2409 109),Z6200,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3260 u128 128),Z7207,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3282 60) 64),Z7344,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4451,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u97 97),Z5298,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2494 49),Z6354,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z267,Z3564,Z7771,Z267⟩,⟨(R u8 Z1215 8),Z4703,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1983,Z5554,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3794,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,(R (R Z4980 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2189,(R Z5790 u103 103),Z2189,Z2189⟩,⟨Z2853,Z6860,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5058,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7066,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3359,Z7534,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1120,Z4526,Z1120,Z1120⟩,⟨(R u98 Z1847 98),Z5434,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3614,Z7809,(R u8 Z309 8)⟩,⟨Z1254,(R (R Z4912 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u8 Z2037 8),(R Z5617 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2764,Z6682,Z2764,Z2764⟩⟩,⟨⟨(R Z559 u76 76),Z3874,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,(R (R Z4998 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2221,(R Z5837 u103 103),Z2221,Z2221⟩,⟨(R Z2887 u128 128),Z6909,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4194,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),(R Z5140 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6080,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7113,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7613,(R u1 Z103 1)⟩,⟨Z1146,Z4567,Z1146,Z1146⟩,⟨Z1864,Z5477,Z1864,Z1864⟩,⟨(R u49 Z2577 49),Z6482,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3679,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1322,(R (R Z4930 u12 12) u76 76),Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z5698,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,Z6740,Z2783,Z2783⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4066 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨(R u60 Z2959 60),Z6974,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4314,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u64 Z1624 64),Z5179,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2381,Z6138,Z2381,Z2381⟩,⟨(R Z3205 u128 128),Z7146,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3503,Z7671,(R u84 Z177 84)⟩,⟨Z1190,(R Z4635 u103 103),Z1190,Z1190⟩,⟨(R Z1950 u34 34),Z5521,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2616 113),Z6576,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z4962 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2158 u34 34),Z5734,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2828,Z6821,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4102 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6006,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3005 60),Z7009,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z1031 84),Z4378,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5242,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2421 109),Z6220,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3266 64),Z7275,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,Z7371,(R u65 Z29 65)⟩,⟨Z1096,Z4471,Z1096,Z1096⟩,⟨Z1824,Z5305,Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3574,Z7779,Z290⟩,⟨(R Z1223 u20 20),Z4715,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1998,(R Z5565 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2726 113),Z6644,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z525,Z3818,Z525,Z525⟩,⟨Z1393,(R (R Z4985 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2199,Z5797,Z2199,Z2199⟩,⟨(R u64 Z2858 64),Z6871,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4159 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z6055,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7095,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z7542,(R u65 Z69 65)⟩,⟨Z1128,Z4534,Z1128,Z1128⟩,⟨Z1851,Z5449,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6458,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3619,Z7825,Z343⟩,⟨(R u93 Z1281 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5642,Z2042,Z2042⟩,⟨Z2771,Z6696,Z2771,Z2771⟩⟩,⟨⟨(R Z563 u76 76),Z3880,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1420 60),(R (R Z5003 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2229,Z5846,Z2229,Z2229⟩,⟨(R Z2892 u128 128),Z6947,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z934,Z4215,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5148,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z6092,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3076 60),Z7119,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7635,(R u65 Z117 65)⟩,⟨Z1155,(R Z4591 u103 103),Z1155,Z1155⟩,⟨(R u45 Z1885 45),Z5489,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2588 49),Z6499,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3686,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1329,(R (R Z4935 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨Z2787,Z6759,Z2787,Z2787⟩⟩,⟨⟨Z696,(R (R Z4074 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z5978,Z2247,Z2247⟩,⟨Z2979,Z6978,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1018 84),Z4334,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1644 80),Z5186,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7150,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3528,Z7697,(R u65 Z221 65)⟩,⟨Z1196,Z4651,Z1196,Z1196⟩,⟨(R u98 Z1957 98),Z5528,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u60 Z2645 60),Z6584,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z478,Z3741,Z478,Z478⟩,⟨Z1359,(R (R Z4967 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u98 Z2164 98),Z5743,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2836 u103 103),Z6831,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z768,(R (R Z4107 u12 12) u76 76),Z768,Z768⟩,⟨Z1500,(R (R Z5040 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z7017,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1035 84),Z4402,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5262,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u64 Z2449 64),Z6244,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7320,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,Z7390,(R u1 Z36 1)⟩,⟨Z1106,Z4507,Z1106,Z1106⟩,⟨Z1828,Z5312,Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z6408,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3586,Z7785,(R Z294 u72 72)⟩,⟨(R u84 Z1232 84),Z4731,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2002,Z5577,Z2002,Z2002⟩,⟨Z2748,Z6660,Z2748,Z2748⟩⟩,⟨⟨(R Z534 u12 12),Z3833,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1401,(R (R Z4990 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨Z2870,Z6889,Z2870,Z2870⟩⟩,⟨⟨Z900,Z4170,Z900,Z900⟩,⟨(R u93 Z1536 93),Z5101,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),Z6060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3061 60),Z7100,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,Z7559,(R u1 Z89 1)⟩,⟨Z1135,Z4546,Z1135,Z1135⟩,⟨(R u98 Z1855 98),Z5459,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2553 113),Z6466,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3649,Z7846,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2046 8),(R Z5664 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2775,Z6720,Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3885,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,Z5856,Z2233,Z2233⟩,⟨(R u113 Z2927 113),Z6953,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z957 u20 20),Z4227,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5161,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7124,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7653,(R u65 Z127 65)⟩,⟨Z1171,Z4603,Z1171,Z1171⟩,⟨(R (R Z1920 u97 97) u103 103),Z5498,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z6512,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3710,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1343,(R (R Z4954 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5720,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,Z6798,Z2803,Z2803⟩⟩,⟨⟨Z722,(R (R Z4082 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1488 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2256 60),Z5986,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2991,Z6985,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1023 84),Z4350,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5217,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6164,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3254,Z7155,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3538,Z7706,(R u65 Z233 65)⟩,⟨Z1200,Z4671,Z1200,Z1200⟩,⟨(R u98 Z1963 98),(R Z5534 u103 103),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2666,Z6604,Z2666,Z2666⟩⟩,⟨⟨Z491,Z3761,Z491,Z491⟩,⟨Z1365,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1365,Z1365⟩,⟨Z2174,Z5749,Z2174,Z2174⟩,⟨Z2840,Z6848,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4119 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z6022,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z7029,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1039 84),Z4414,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1783,Z5275,Z1783,Z1783⟩,⟨(R u80 Z2470 80),Z6260,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3274 64),Z7325,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3279 64),Z7334,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z4439 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5288 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2490 49),Z6284,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3545,Z7725,(R u8 Z261 8)⟩,⟨(R u8 Z1209 8),Z4694,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u98 Z1969 98),(R Z5543 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2681,Z6620,Z2681,Z2681⟩⟩,⟨⟨(R Z506 u76 76),Z3767,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1377,(R (R Z4977 u12 12) u76 76),Z1377,Z1377⟩,⟨(R u98 Z2180 98),Z5777,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2847,Z6856,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4138,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z7059,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7509,(R u65 Z62 65)⟩,⟨Z1114,Z4519,Z1114,Z1114⟩,⟨(R Z1839 u34 34),Z5426,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2522,Z6428,Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3595,Z7803,(R Z299 u72 72)⟩,⟨Z1242,(R (R Z4909 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2033,Z5593,Z2033,Z2033⟩,⟨Z2760,Z6678,Z2760,Z2760⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1409,(R (R Z4995 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2218,(R Z5828 u103 103),Z2218,Z2218⟩,⟨Z2879,Z6898,Z2879,Z2879⟩⟩,⟨⟨(R Z907 u20 20),Z4183,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),Z5133,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z6074,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3066 60),Z7110,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,Z7598,(R u1 Z100 1)⟩,⟨Z1143,(R Z4558 u103 103),Z1143,Z1143⟩,⟨(R u98 Z1860 98),Z5474,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6476,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3674,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1315,(R (R Z4927 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2070,Z5693,Z2070,Z2070⟩,⟨Z2780,Z6726,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4062 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,Z5935,Z2238,Z2238⟩,⟨Z2942,Z6965,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z967 84),Z4247,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),(R Z5170 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z6128,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3169 64),Z7139,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7662,Z141⟩,⟨Z1184,Z4619,Z1184,Z1184⟩,⟨(R Z1947 u34 34),Z5508,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z4959 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2136,(R Z5728 u103 103),Z2136,Z2136⟩,⟨Z2818,Z6813,Z2818,Z2818⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4095 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,Z6000,Z2279,Z2279⟩,⟨(R Z2996 u124 124),Z7003,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1028 84),Z4366,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 Z1751 98),Z5231,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2411 109),Z6208,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3261 u128 128),Z7235,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3283 60) 64),Z7345,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5299,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3566,Z7773,Z281⟩,⟨Z1216,Z4706,Z1216,Z1216⟩,⟨Z1984,(R Z5561 u103 103),Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6634,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z3799,Z510,Z510⟩,⟨Z1388,(R (R Z4981 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2191,(R Z5791 u103 103),Z2191,Z2191⟩,⟨(R u64 Z2854 64),Z6863,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4151,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5064,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3054 60),Z7082,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3361,Z7539,(R u65 Z66 65)⟩,⟨Z1124,Z4527,Z1124,Z1124⟩,⟨(R u98 Z1848 98),Z5438,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3615,Z7810,(R u8 Z310 8)⟩,⟨(R u29 Z1255 29),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2038,Z5620,Z2038,Z2038⟩,⟨Z2768,Z6683,Z2768,Z2768⟩⟩,⟨⟨(R Z560 u76 76),Z3875,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1413,(R (R Z5000 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2223,Z5842,Z2223,Z2223⟩,⟨(R Z2888 u128 128),Z6911,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4199,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1566 29),Z5142,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z6082,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7114,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z7618,(R u1 Z104 1)⟩,⟨Z1147,Z4575,Z1147,Z1147⟩,⟨Z1869,Z5479,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z6484,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3680,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1323,(R (R Z4931 u12 12) u76 76),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5700,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2784,Z6741,Z2784,Z2784⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4067 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u60 Z2962 60),Z6975,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z988,Z4318,Z988,Z988⟩,⟨(R Z1627 u16 16),Z5182,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2382,Z6140,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z7147,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3505,Z7675,(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,(R Z4642 u103 103),Z1191,Z1191⟩,⟨(R u98 Z1951 98),Z5522,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2617 113),Z6579,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3735,Z455,Z455⟩,⟨Z1356,(R (R Z4964 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨Z2831,Z6822,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4103 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6008,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3006 60),Z7010,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z1032 84),Z4379,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5253,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u109 Z2424 109),Z6224,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3267 64),Z7278,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,Z7372,(R u65 Z31 65)⟩,⟨Z1099,(R Z4483 u103 103),Z1099,Z1099⟩,⟨Z1825,Z5306,Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3575,Z7780,Z291⟩,⟨(R u84 Z1228 84),Z4718,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1999,Z5567,Z1999,Z1999⟩,⟨Z2731,Z6648,Z2731,Z2731⟩⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,⟨Z1394,(R (R Z4986 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4163,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5094 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7096,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3395,Z7543,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1131,Z4535,Z1131,Z1131⟩,⟨Z1852,Z5454,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6460,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3620,Z7834,(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z5643,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2772,Z6704,Z2772,Z2772⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨(R u60 Z1426 60),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨Z2893,Z6948,Z2893,Z2893⟩⟩,⟨⟨Z936,Z4219,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5152,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z6096,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7120,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z7638,(R u65 Z118 65)⟩,⟨Z1158,Z4595,Z1158,Z1158⟩,⟨(R u45 Z1886 45),Z5492,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3688,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1330,(R (R Z4936 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5717 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,Z6766,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4075 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1485 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z5980,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2982,Z6979,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4338 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1646 80),Z5192,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2386 45),Z6150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,Z7152,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3531,Z7699,(R u65 Z226 65)⟩,⟨Z1197,Z4655,Z1197,Z1197⟩,⟨Z1960,Z5530,Z1960,Z1960⟩,⟨(R Z2651 u20 20),Z6588,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z480 u12 12),Z3756,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1360,(R (R Z4968 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2165,Z5745,Z2165,Z2165⟩,⟨(R Z2837 u103 103),Z6833,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z776,(R (R Z4114 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1501 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3041,Z7019,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1036 84),Z4403,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z5264,Z1765,Z1765⟩,⟨(R u64 Z2452 64),Z6246,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7321,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3335,Z7493,(R u1 Z37 1)⟩,⟨Z1107,Z4510,Z1107,Z1107⟩,⟨Z1835,Z5421,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3589,Z7789,(R Z295 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z4904 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2003,Z5579,Z2003,Z2003⟩,⟨Z2749,Z6664,Z2749,Z2749⟩⟩,⟨⟨(R Z536 u12 12),Z3837,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1402,(R (R Z4991 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2213,(R Z5821 u103 103),Z2213,Z2213⟩,⟨Z2872,Z6890,Z2872,Z2872⟩⟩,⟨⟨Z901,Z4171,Z901,Z901⟩,⟨Z1552,Z5110,Z1552,Z1552⟩,⟨(R u109 Z2326 109),Z6066,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3062 60),Z7102,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,Z7569,(R u1 Z90 1)⟩,⟨Z1137,Z4547,Z1137,Z1137⟩,⟨(R u98 Z1856 98),Z5462,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6468,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3651,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2049 8),Z5668,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2776,Z6722,Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4050 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),(R (R Z5008 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2234,Z5859,Z2234,Z2234⟩,⟨(R u113 Z2928 113),Z6956,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z958 u20 20),Z4231,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z5163,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7125,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7655,(R u65 Z128 65)⟩,⟨Z1172,Z4606,Z1172,Z1172⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z6514,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3712,Z406,Z406⟩,⟨Z1344,(R (R Z4955 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z5723,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,Z6801,Z2807,Z2807⟩⟩,⟨⟨Z724,(R (R Z4083 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2259 60),Z5988,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2992,Z6986,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1024 84),Z4351,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2396 45),Z6184,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3255,Z7158,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3539,Z7708,(R u65 Z239 65)⟩,⟨Z1201,Z4675,Z1201,Z1201⟩,⟨Z1965,Z5536,Z1965,Z1965⟩,⟨(R u84 Z2667 84),Z6608,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z492,Z3762,Z492,Z492⟩,⟨Z1368,(R (R Z4972 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u98 Z2176 98),Z5752,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2841,Z6849,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z819 80),Z4122,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1505 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6024,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,Z7045,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1040 84),Z4415,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1787,(R Z5277 u103 103),Z1787,Z1787⟩,⟨(R u80 Z2474 80),Z6268,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7326,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34702 ok34702)
