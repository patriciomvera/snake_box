import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310323383) (lf 8560172045895129923620) (lf 57349)) (node (lf 86441664234464075638292494) (lf 123155503644696) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9298023808193998979228) (lf 138550545711156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056403) (lf 8707601867903835865096) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 141304358904001) (lf 9076861041537218084932) (lf 110511187370119)) (node (lf 1908901) (lf 131953610063926) (lf 1908901) (lf 1908901)) (node (lf 126458200121478) (lf 1130512367248523272) (lf 126458200121478) (lf 126458200121478)) (node (lf 1990885) (lf 9445669791436188024844) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3211559) (lf 12013723795) (lf 12013723795)) (node (lf 1974447) (lf 9371729699350954491928) (lf 1974447) (lf 1974447)) (node (lf 130306155323589) (lf 114359611818016) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3440987) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 1062963871671484496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084153425) (lf 1071946878649925664) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 4630585349) (lf 2056427) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 53330676293663) (lf 1277980) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292335) (lf 112163071557696) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 8707745983091911983112) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3260675) (lf 9076897071433748742214) (lf 13624500363)) (node (lf 15772016811) (lf 131954818023496) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 1062934733606715404) (lf 4899512329) (lf 4899512329)) (node (lf 15906709733) (lf 1071934784021987342) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 1062939682415673380) (lf 5436399631) (lf 5436399631)) (node (lf 132507057873101) (lf 738672804677025814) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677910025) (lf 3228009) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 6715398563727063498796) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839052823) (lf 1108015261108060268) (lf 5839052823) (lf 5839052823)) (node (lf 17248952557) (lf 1071957873766367264) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 13221798021) (lf 70927023792239) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 11611185285) (lf 95669054717996) (lf 11611185285) (lf 11611185285)) (node (lf 17248559295) (lf 138551887888456) (lf 17248559295) (lf 17248559295)) (node (lf 8523604055) (lf 8707908112678497615880) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3178765) (lf 9445840978799563292776) (lf 112711552966797)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (node (lf 1044949476249747652) (lf 1153059502846640142) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986864231) (lf 7674674275065304383502) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136283269) (lf 3506497) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 95667980976156) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 1153059504457252902) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 9076536757075279380502) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 828746454143238280) (lf 3277175) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 112161729380396) (lf 1564851) (lf 1564851)) (node (lf 1108007568553853078) (lf 5534662808028219293704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 1107994367903711264) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 2105473) (lf 8560181070686570725444) (lf 13355786375)) (node (lf 15503581351) (lf 1425454) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 139653010145376) (lf 125908377182341) (lf 125908377182341)) (node (lf 8657838113) (lf 936825693675978764) (lf 8657838113) (lf 8657838113))) (node (node (lf 96217938911367) (lf 3473693) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745452175) (lf 7526983234382605828120) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9445804900524521013262) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3490125) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1130533261996294212) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 8707908120375079010326) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477261) (lf 3441023) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094074925) (lf 131953073193006) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9445408580458776805384) (lf 778333) (lf 778333)) (node (lf 1103514964915290292) (lf 1108016358136594464) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1161938600137375748) (lf 1144050111280365750) (lf 9076680879959936892964) (lf 1161938600137375748)) (node (lf 105014031999119) (lf 139648178307096) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 7896107283534492270646) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490004101) (lf 141304224555201) (lf 8781587036667273412678) (lf 13490004101)) (node (lf 1515657) (lf 109964048269376) (lf 1515657) (lf 1515657)) (node (lf 57729259987013) (lf 1062934733338279944) (lf 57729259987013) (lf 57729259987013)) (node (lf 133056612319460) (lf 6051198666989325418510) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 16174817453) (lf 7896026202248525037592) (lf 16174817453) (lf 16174817453)) (node (lf 121509793800333) (lf 135247849324571) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 8707691946493453205524) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026205551489900690) (lf 3318163) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 109961766567966) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 1062977065811017832) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 936839987327189024) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2483200005) (lf 114852675792889672658288700) (lf 8781713118765142343716) (lf 2483200005)) (node (lf 53330676293657) (lf 95668115193886) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 9298113881832055013440) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 7674737322161552801800) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3416479) (lf 9003056057440805912656) (lf 42333143932939)) (node (lf 24741897609229) (lf 131955086458956) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 1130484879860072462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3211577) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286629) (lf 8855446045267516456984) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449698319) (lf 1130538757407031332) (lf 7449698319) (lf 7449698319)) (node (lf 139104396091621) (lf 1044917583901622294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214797333) (lf 3244397) (lf 2214797333) (lf 2214797333)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 1153059509154873452) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145169) (lf 891820483057057824) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1543577607) (lf 115457101795695841518534718) (lf 7674728341350577111096) (lf 1543577607)) (node (lf 99517413499013) (lf 109962706092076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 9003074032256896827400) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453707914) (lf 3162383) (lf 9445840980998586548332) (lf 918828892453707914)) (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249731208) (lf 1130504671472320532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 6912794663) (lf 8560172033800502018062) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 1130531062167699512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897071) (lf 9445480645749396258838) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101165338640520) (lf 3187075) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 5839167513) (lf 5534689829625983565832) (lf 5839167513) (lf 5839167513)) (node (lf 68727329169461) (lf 1071971067906097184) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208417415) (lf 70927023743073) (lf 9445624786226239815748) (lf 11208417415)) (node (lf 127005875364007) (lf 105565196386356) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 137997836312584) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1153045214564942032) (lf 1107962482066194444) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95668115988618) (lf 3408159) (lf 95668115988618) (lf 95668115988618)) (node (lf 12819226767) (lf 9297870665461944008728) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 1130531059885998102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 738671705165398036) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118207768879251) (lf 3539279) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 1153059506470518852) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 9445795897723312766998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85837127663781805736280076) (lf 3244417) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 7896026217641687826484) (lf 8389107757) (lf 8389107757)) (node (lf 680011) (lf 882780298318970888) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 1153056753127964704) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1138823) (lf 9372058511608756486326) (lf 8707755005684329529380) (lf 1138823)) (node (lf 999903581552459926) (lf 98966515908636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 112162400469046) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 7231952413996934955016) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 1157564759124213952) (lf 8707908146763358076998) (lf 1006739467)) (node (lf 1044936279761125512) (lf 131954281152576) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 1130538755527983112) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 7674521152677973508110) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3522861) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 1130494776941264932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 8560172037099036901396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 1405158271937314840) (lf 116558836432926) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 990909030104334484) (lf 1130538761970434152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074449) (lf 1098969576328445984) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10000343173) (lf 141304224719037) (lf 7305793449980110340134) (lf 10000343173)) (node (lf 10625756967207516209176) (lf 109961766567966) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 131954281152576) (lf 35738222010401) (lf 35738222010401)) (node (lf 14832738461) (lf 9076689871766028861448) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 9076861048134287851600) (lf 9887797121270128132100)) (node (lf 59927477723173) (lf 131955623329876) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 738668412469018638) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7674584203072756809742) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325524299813) (lf 138548666662936) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920481182422974478) (lf 1130512369261789222) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 132507057627309) (lf 1107967979624333334) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31338296188937) (lf 3457393) (lf 31338296188937) (lf 31338296188937)) (node (lf 516139) (lf 7527136367765052981292) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 1153059509691744372) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679219) (lf 1098986069003108384) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 141304358887615) (lf 8560181064089500958776) (lf 2617368583)) (node (lf 56628540203047) (lf 138550008840236) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565911115702276) (lf 131955623329876) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114587351) (lf 9445804897225986129928) (lf 17114587351) (lf 17114587351))) (node (node (lf 25840603750411) (lf 3195157) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130531059751780372) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 8781587005880947834894) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 3162439) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 109961632350236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 1130537659237564472) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324271) (lf 9445561710542689075222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253979) (lf 3416479) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 6510256201) (lf 9002677715489687502856) (lf 6510256201) (lf 6510256201)) (node (lf 134706483601589) (lf 1062977062656868384) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1122313) (lf 70926889525313) (lf 9002947964452679057476) (lf 1122313)) (node (lf 11208532105) (lf 131953475846196) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504451858438) (lf 1130484879457419272) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 140752589668560) (lf 7305793435686459179020) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1543675923) (lf 3244321) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 7895981166252251250712) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 1130537656955863062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 1044916484389994516) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615582834823) (lf 3473751) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 8855211861385427648542) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 1062958374113345606) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 9445831926520331796502) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 846763051944411276) (lf 95667712540696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 9298023803242437673012) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 1062924286098145288) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386258998) (lf 8781397866791225835556) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 1089541) (lf 1007731) (lf 8560226089090658467876) (lf 1089541)) (node (lf 35736342749213) (lf 112160655638556) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575607) (lf 9372026953419035902006) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 8781478916191355863048) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3162371) (lf 8781713137456840015942) (lf 11476770955)) (node (lf 11745468587) (lf 112163608428616) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 1130494775330652172) (lf 5436416069) (lf 5436416069)) (node (lf 7315693605) (lf 747675606019473422) (lf 7315693605) (lf 7315693605))) (node (node (lf 83417800140907063963435012) (lf 3506479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308936883) (lf 8855355973274968883224) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 1130512369127571492) (lf 5436432455) (lf 5436432455)) (node (lf 62129722466349) (lf 8707908119275567382548) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18143619768329) (lf 3309923) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 9298239963929923944478) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 1130534364192292972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175194321) (lf 891813885987192864) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 11074117765) (lf 9445872513900345000124) (lf 9076689888258703278118) (lf 11074117765)) (node (lf 1315106069726666756) (lf 131951999451166) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 96718788228421268288241696) (lf 117661166649416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 8781587002582412951560) (lf 794719) (lf 794719))) (node (node (lf 112711552835723) (lf 3227913) (lf 9445840965605423759440) (lf 112711552835723)) (node (lf 11068532865973856059404) (lf 1753174) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 1130511268139532302) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9002749776382260445198) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 1130533259983028262) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 7231862349700968775702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122774184073) (lf 3195253) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 9298023798844391161900) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951430) (lf 7674476113383164837896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 1044943972181000224) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4765048839) (lf 9445881521099734106302) (lf 9445669815625443835960) (lf 4765048839)) (node (lf 1324114368627269638) (lf 105564793733166) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111478853765) (lf 138552827412566) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321697) (lf 6051198665889813790732) (lf 6510321697) (lf 6510321697))) (node (node (lf 2080497671) (lf 3326231) (lf 2080497671) (lf 2080497671)) (node (lf 11142112669538808283150) (lf 9371648634557661675544) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921869) (lf 1130537656821645332) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832446984211) (lf 3293511) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772796967) (lf 9371864809538799108124) (lf 31339772796967) (lf 31339772796967)) (node (lf 131956429430984) (lf 1130517868833275972) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735787) (lf 8560181045397803286550) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 1549291054145634328) (lf 7305586267904576503816) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 134705544077493) (lf 1153049056546455584) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9740205143286557491204) (lf 141304359002353) (lf 9003056050843736145988) (lf 9740205143286557491204)) (node (lf 1908903) (lf 105565330604086) (lf 1908903) (lf 1908903)) (node (lf 126458200129735) (lf 1130504670667014152) (lf 126458200129735) (lf 126458200129735)) (node (lf 942183) (lf 9076689873965052117004) (lf 942183) (lf 942183))) (node (node (lf 82814444134824463330082835) (lf 3260709) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433773) (lf 7527055291976643887128) (lf 1433773) (lf 1433773)) (node (lf 130305886871749) (lf 138001057775648) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 6125057704176870785044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532435) (lf 3293529) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852433477) (lf 1130538759688732742) (lf 7852433477) (lf 7852433477)) (node (lf 70926084202601) (lf 882795691481792544) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 8855392017465150701620) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1152996279987732488) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 8560118002699601379364) (lf 140204310421719) (lf 140204310421719)))))) (node (node (node (node (node (lf 155653) (lf 140204310192311) (lf 8707745998485074772004) (lf 155653)) (node (lf 86441664369572614550798358) (lf 131951596797976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 9076536749378697986056) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 141304358772929) (lf 9445831951809099235396) (lf 13490004103)) (node (lf 12416491657) (lf 1490998) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 936833943771676680) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 9003056020057410568204) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3260711) (lf 14161207443) (lf 14161207443)) (node (lf 16174817455) (lf 6715425574329711493144) (lf 16174817455) (lf 16174817455)) (node (lf 114912724033677) (lf 138002668584992) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8560027921910960783380) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 3473755) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 9297978755151535980574) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 1130533262801600592) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279995991999184976) (lf 1107975676205760544) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 9445669804630327558180) (lf 1409392645)) (node (lf 35736342732825) (lf 138548935098396) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292319) (lf 7896161332227578953792) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 9002893888271801679880) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 9445840960107865620550) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 1638472) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 1130533258238197772) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1098956382188863502) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3408183) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 8855401009271242670104) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376005647) (lf 1130533259848810532) (lf 6376005647) (lf 6376005647)) (node (lf 139104127639757) (lf 828744798566613014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825410071) (lf 3260777) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 95669054717996) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 1108015258960576620) (lf 7986667543) (lf 7986667543)) (node (lf 16175177937) (lf 1098979471933243424) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 7231862348606289805445) (lf 115457138711704186634747998) (lf 9445777892120896274470) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 98967589650476) (lf 15369347237) (lf 15369347237)) (node (lf 17248559293) (lf 139651399532616) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 9076842994153359736840) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3195149) (lf 9003083094431732973676) (lf 774704907278172292)) (node (lf 130303739125901) (lf 139654083887216) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 1130485979774369812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 9371729701549977747484) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 1130511270958104632) (lf 7584096337) (lf 7584096337)) (node (lf 9298226494919463764140) (lf 9445471638550141501462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84122707067016) (lf 3309943) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 639585916024897544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1153030364848504864) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 70927023841393) (lf 8707755023276515573828) (lf 10134610055)) (node (lf 12282290311) (lf 138550143057966) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276964864197) (lf 138554572243056) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 106390194929471084095471648) (lf 1044912086343483404) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 783713206178758790) (lf 3490077) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452267) (lf 7895918115857467949080) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140365) (lf 1130504671606538262) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282160193960349040712) (lf 9076897040647423164430) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517546408279848181766) (lf 3359055) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633258007) (lf 123155772080156) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 1130534361507938372) (lf 7718232147) (lf 7718232147)) (node (lf 140203773485231) (lf 9076843001849941131286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521677) (lf 3473791) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094074909) (lf 9372026949020989390894) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 738665108095631368) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 1153052355081388064) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1106053) (lf 1144050111280234678) (lf 9445615761434799013924) (lf 1106053)) (node (lf 122606218043535) (lf 86871887822876) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 8855337975369133785142) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525))) (node (node (lf 13490135177) (lf 141303419248833) (lf 9002947965552190685254) (lf 13490135177)) (node (lf 1908921) (lf 112163071557696) (lf 1908921) (lf 1908921)) (node (lf 40136939708425) (lf 1130533257969762312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 8781316789903305113614) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3375405) (lf 29139004465171) (lf 29139004465171)) (node (lf 1974465) (lf 100065759117336) (lf 1974465) (lf 1974465)) (node (lf 130305886822541) (lf 135248185573408) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 9002839851673342902292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 3375457) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 8855355976573503766558) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 1130533264412213352) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 1044926379994693664) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630683653) (lf 114852675792889672121417788) (lf 9076861023945032040484) (lf 4630683653)) (node (lf 10625612834976808796184) (lf 98966650126366) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 8265105220901695832128) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 8560181037701221892104) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3449251) (lf 9076843033735778336848) (lf 42334217805837)) (node (lf 59926403964965) (lf 1671244) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028745) (lf 85221680873486) (lf 7047028745) (lf 7047028745)) (node (lf 15906676933) (lf 6789140487533087719438) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670547) (lf 3277113) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 123155503644696) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 1153059504323035172) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823949) (lf 1062931982679539734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759285257) (lf 3285391) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 9297969755648862617644) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 1130537662861443182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248952529) (lf 936856480001851424) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 2617319431) (lf 141304358953199) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 9076861008551869251592) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3244303) (lf 9445840982098098176110) (lf 7527046286980775231620)) (node (lf 12684992653) (lf 5829873772398985314328) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 1130511268542185492) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8781532962685419290638) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 3260741) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 9297978754052024352796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1062950677531951160) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 7305739397988488773654) (lf 8523751535) (lf 8523751535))) (node (node (lf 101165338624136) (lf 3219847) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466523) (lf 138550008840236) (lf 1466523) (lf 1466523)) (node (lf 6510272585) (lf 666607513789169672) (lf 6510272585) (lf 6510272585)) (node (lf 13724904574675183108148) (lf 1098992666072973344) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355901063) (lf 70927023743041) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 1035927981531652230) (lf 112162266251316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964839556) (lf 129752774959212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709958095056) (lf 1152998479010988044) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988614) (lf 3440927) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040583343) (lf 9371657641756916432920) (lf 16040583343) (lf 16040583343)) (node (lf 100344237589254090412032012) (lf 1062934734277804054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551800392) (lf 828743699054985236) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 87421443301511) (lf 3375445) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 139648446742556) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 1130517868967493702) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 9076870023447705403414) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663780156267462668) (lf 85772107743256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 8264961099116549947444) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608356753915930) (lf 891787497707929608) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 6789149506826970382372) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1204359) (lf 2056315) (lf 9002902910864219226148) (lf 1204359)) (node (lf 999903581552459918) (lf 100066027552796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 116560447045686) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 7305739390291907379208) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885787659) (lf 9482770506746634698944) (lf 8781695123058330501190) (lf 2885787659)) (node (lf 1400875) (lf 1572928) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1153006725885853704) (lf 7047028807) (lf 7047028807)) (node (lf 7047258149) (lf 8781325797102559870990) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3359023) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405331) (lf 105563317338136) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 1130504672546062372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930564993069) (lf 9002893894868871446548) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 117658348077086) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364884) (lf 1153049058358591592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194345) (lf 1107976775717404704) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11074084997) (lf 141304224653501) (lf 7674728331454972461094) (lf 11074084997)) (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 70922862534689) (lf 9298239982621621616704) (lf 70922862534689) (lf 70922862534689)) (node (lf 16980353181) (lf 9445624753240890982408) (lf 16980353181) (lf 16980353181))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 9445795929609149972560) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 1736788) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1130493675953225742) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3440955) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 139648178307096) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 1130517866820010022) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127590605) (lf 1153003976569126934) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797321) (lf 3482023) (lf 2214797321) (lf 2214797321)) (node (lf 417835) (lf 7822284272944942678060) (lf 417835) (lf 417835)) (node (lf 135804653068487) (lf 1153059509825962102) (lf 135804653068487) (lf 135804653068487)) (node (lf 111830139851395719213236274) (lf 1107993268392067104) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4764852231) (lf 140204310388959) (lf 9076689898154307928120) (lf 4764852231)) (node (lf 56628003266567) (lf 139649520484396) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111747322053) (lf 9372026969911710318676) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 9445831918823750402056) (lf 14967038111) (lf 14967038111))) (node (node (lf 2080497675) (lf 3277077) (lf 2080497675) (lf 2080497675)) (node (lf 25841409253391) (lf 7895909108658213191704) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 1062934734143586324) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 9002947934765865107470) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 7822338307344378200092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130538758749208632) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449960495) (lf 7305793441184017317910) (lf 7449960495) (lf 7449960495))) (node (node (lf 221203) (lf 3441021) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 6510256153) (lf 675614713043927048) (lf 6510256153) (lf 6510256153)) (node (lf 139104664461525) (lf 1071984262045827104) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1188963496369373188) (lf 70926889394241) (lf 9076734940747651481668) (lf 1188963496369373188)) (node (lf 15637733541) (lf 1474612) (lf 15637733541) (lf 15637733541)) (node (lf 127008023060679) (lf 1130485978969063432) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589652176) (lf 8560172032700990390284) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971407) (lf 8855211858086892765208) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 1130538756467507222) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 1062930883167911956) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879239) (lf 3178841) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 94568603549726) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704933445) (lf 1130533262130511942) (lf 5704933445) (lf 5704933445)) (node (lf 1974385) (lf 9445840933719586553878) (lf 1974385) (lf 1974385))) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980123837) (lf 7822320306140008218676) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 1071931485487104008) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 7231952429390097743908) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 872488965) (lf 2072827) (lf 8707800041680603316260) (lf 872488965)) (node (lf 53328528793629) (lf 116558702215196) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 138550679928886) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 7305793433487435923464) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3187075) (lf 9076861042636729712710) (lf 13624254603)) (node (lf 11611234443) (lf 116561655005256) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1130504670935449612) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 828740400520101902) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980732527781374738436) (lf 3522863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 112160387203096) (lf 12282388627) (lf 12282388627)) (node (lf 7449747531) (lf 936838892849070116) (lf 7449747531) (lf 7449747531)) (node (lf 68726792233005) (lf 9003056024455457079316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31338296188951) (lf 3342691) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719513) (lf 138549069316126) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 1099008061853302892) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 936849882931986464) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221601413) (lf 9445872513899808129212) (lf 9002947947960004640806) (lf 13221601413)) (node (lf 1315106070263537668) (lf 1294366) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705601568) (lf 123158724870216) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8523620447) (lf 9002947931467330224136) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049477) (lf 3260681) (lf 9003074085033454960744) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 131956428636256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 936833944174329870) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 9076536752677232869390) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626117) (lf 3375425) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 94568469331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1130534359494672422) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167116) (lf 7305649325995941199894) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715094462613) (lf 3277173) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7527172396562072010796) (lf 1548459) (lf 1548459)) (node (lf 999917328870719638) (lf 8559919828922833928200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 1062958370958917664) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 9445881521099733975230) (lf 8781713129760258621496) (lf 9597689991)) (node (lf 1324114369164140550) (lf 112161863598126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 70925010313297) (lf 9445408582657800060940) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 3154370575) (lf 3375389) (lf 3154370575) (lf 3154370575)) (node (lf 11142328842320922066958) (lf 6346391613663047041048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 42336231399437) (lf 1130538756333289492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 9445795893325266255886) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3342663) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 116558702215196) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 1044942876092203076) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 9445624760937472376854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 9298077843139431333934) (lf 4362575917) (lf 4362575917)) (node (lf 1549285556453179416) (lf 8707538817509052563464) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 1135041812513980628) (lf 1099008059235991584) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1188989885655097350) (lf 141304359002337) (lf 9076843027138708570180) (lf 1188989885655097350)) (node (lf 12416508041) (lf 109963377180726) (lf 12416508041) (lf 12416508041)) (node (lf 117661167575174) (lf 882790748243132424) (lf 117661167575174) (lf 117661167575174)) (node (lf 1594336947366314084) (lf 8560226075896518934540) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 12953444525) (lf 7895990173451506008088) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 138001863180320) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 6789140490831622602772) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 3342681) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 1153059506604736582) (lf 5704818709) (lf 5704818709)) (node (lf 62129856913489) (lf 891802890870751264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 9076626836764408348708) (lf 140204310421687) (lf 140204310421687)))))) (node (node (node (node (node (lf 155655) (lf 135805189939383) (lf 8781532974780047196196) (lf 155655)) (node (lf 86441664369572614550798350) (lf 1245208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362592311) (lf 7822284278442500816950) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 7231871349203642138632) (lf 2056395) (lf 2056395))) (node (node (lf 10268778629) (lf 141304224686305) (lf 8560226107782356140102) (lf 10268778629)) (node (lf 15637880997) (lf 138550679928886) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 1044920334828765192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 9445777877827245113356) (lf 1990887) (lf 1990887))) (node (node (lf 14161436819) (lf 3309863) (lf 14161436819) (lf 14161436819)) (node (lf 1581229) (lf 7379508360984463310872) (lf 1581229) (lf 1581229)) (node (lf 130306155323533) (lf 138004279394336) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 9076536755975767752724) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 3490139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 9371765731446508404766) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 1130538760359821392) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380161132323242064) (lf 1153011673150554144) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 2483134469) (lf 70926889361469) (lf 8781695104366632828964) (lf 2483134469)) (node (lf 53328528777241) (lf 139648446742556) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325175) (lf 8265096213702441074752) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 9076680864566774104072) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3293443) (lf 8707908152260916215888) (lf 1155085)) (node (lf 1053937981860438154) (lf 116561923440716) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7047094345) (lf 1130537656284774412) (lf 7047094345) (lf 7047094345)) (node (lf 15638241477) (lf 1107963581577822222) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 3424567) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 117657945423896) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747471) (lf 1130534359360454692) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 891795194289324054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619751945) (lf 3309929) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 9371729710346070769708) (lf 12953526425) (lf 12953526425)) (node (lf 65426781003847) (lf 1130538762238869612) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419314385) (lf 1107986671322202144) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1105927) (lf 115457138711704186634616894) (lf 9076861025044543668262) (lf 1105927)) (node (lf 12148056197) (lf 100067101294636) (lf 12148056197) (lf 12148056197)) (node (lf 17248559289) (lf 116561923440716) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479))) (node (node (lf 918820095354028164) (lf 3244301) (lf 9076870070726705397868) (lf 918820095354028164)) (node (lf 12684992677) (lf 2064508) (lf 12684992677) (lf 12684992677)) (node (lf 1044945627757707400) (lf 1130493676355878932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798663) (lf 7305793436785970806798) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 98966515908636) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418185) (lf 1130512370469748792) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 7305658333195195957270) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101165338640532) (lf 3342711) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 6510272597) (lf 8707502788712033533960) (lf 6510272597) (lf 6510272597)) (node (lf 68727329415221) (lf 1044949469739221024) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11208351879) (lf 70927023841377) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 15503646887) (lf 139649654702126) (lf 15503646887) (lf 15503646887)) (node (lf 954875284611965060) (lf 139654083887216) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 141302345490641) (lf 1071933684510359564) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 86871016292486) (lf 3522845) (lf 86871016292486) (lf 86871016292486)) (node (lf 11745419407) (lf 8855148807692109463576) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 1130511268676403222) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551800420) (lf 675621310113693716) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 87421443301523) (lf 3408207) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 131951865233436) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1130537660042870852) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 9445777883324803252246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537050976269) (lf 3506559) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 1007709) (lf 747672307484590088) (lf 1007709) (lf 1007709)) (node (lf 1135041811574325428) (lf 1108019656671526944) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1138821) (lf 1112522164304265398) (lf 7674737337554715590692) (lf 1138821)) (node (lf 855771350710796430) (lf 94568469331996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 9076545756577952743432) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 1157564759124345056) (lf 9076734941847163109446) (lf 900803497552822404)) (node (lf 1908873) (lf 116561118134336) (lf 1908873) (lf 1908873)) (node (lf 5436416071) (lf 1130534357481406472) (lf 5436416071) (lf 5436416071)) (node (lf 7315726437) (lf 675618011578810382) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190509587) (lf 3391789) (lf 46731190509587) (lf 46731190509587)) (node (lf 131954281660588) (lf 7822284261949826400280) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898132676) (lf 140747891277856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7305793440084505690132) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 3408225) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405154423445291032) (lf 112160789856286) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470204565) (lf 1130534363923857512) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 1062940778772611104) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4630814725) (lf 114852565098911132447113276) (lf 9445840941416167948324) (lf 4630814725)) (node (lf 10625756950164884652056) (lf 100066161770526) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9371810785588483047582) (lf 117660629778496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832803997) (lf 8707754990291166740488) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9445777915210640457808) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 138552156323916) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 738668406630473742) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 7231862345302922264590) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 3309881) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 131951596797976) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 1130504672680280102) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091597) (lf 1071939182068498454) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677893641) (lf 3375473) (lf 1677893641) (lf 1677893641)) (node (lf 499755) (lf 8855256905078282829868) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 1130538762373087342) (lf 135804116164807) (lf 135804116164807)) (node (lf 1990771) (lf 1044942872669356064) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 141304358953151) (lf 9445615772429915291704) (lf 4764803079)) (node (lf 1026919682631049348) (lf 131952938975276) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 139651667968076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114603743) (lf 9445795890026731372552) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828892453707908) (lf 3424531) (lf 9445840985396633059444) (lf 918828892453707908)) (node (lf 15906218125) (lf 6420169582758764707864) (lf 15906218125) (lf 15906218125)) (node (lf 630859) (lf 1130512368053829652) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 8560181040999756775438) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 3293509) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579145) (lf 1130533261190987832) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 7674674279463350894614) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 6510272537) (lf 6789068426640514777096) (lf 6510272537) (lf 6510272537)) (node (lf 139104664576213) (lf 1107999865461932064) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13356032135) (lf 70927023611969) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 1368229) (lf 116560312827956) (lf 1368229) (lf 1368229)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 140752589668572) (lf 7231862344203410636812) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 783713206178758790) (lf 3473695) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452239) (lf 6420241640352802766872) (lf 16040452239) (lf 16040452239)) (node (lf 100344827885064449117683724) (lf 1130533258909286422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551784008) (lf 882786895388737556) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 100615985504407) (lf 3424597) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1044943975603830854) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 9445804904922567524374) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 103914386137229) (lf 86871619387416) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 936823494652723208) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390102) (lf 7305658340891777351716) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1204363) (lf 1024123) (lf 9076689887159191650340) (lf 1204363)) (node (lf 8191210140077751713934) (lf 105563585773596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 117659958689846) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 7674674271766769500168) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033271307) (lf 1157564758318907584) (lf 9076843028238220197958) (lf 5033271307)) (node (lf 3154485291) (lf 138551351017536) (lf 3154485291) (lf 3154485291)) (node (lf 4899528713) (lf 1153059502443986952) (lf 4899528713) (lf 4899528713)) (node (lf 7852630117) (lf 9445408583757311688718) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004465157) (lf 3408175) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 109961363914776) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 8560181044298291658772) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31337759301653) (lf 3162467) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639157) (lf 123155906297886) (lf 12416639157) (lf 12416639157)) (node (lf 1098995421161226388) (lf 1153059508886437992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363537) (lf 1153012772662198304) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 13221568645) (lf 9445872513900345131228) (lf 9445615762534310641702) (lf 13221568645)) (node (lf 1315079681447600132) (lf 116558836432926) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806208975238779568160) (lf 138551351017536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3178761) (lf 9445804936808404729936) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 138552693194836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 1130494775464869902) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 8707601871202370748430) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190661) (lf 3506491) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7084261378811794538524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 1130531060959739942) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127590573) (lf 6125057705276382412822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825475609) (lf 3424627) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558540946620442) (lf 8855301941074556616748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122609976533143) (lf 7231754255613330292744) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 1153029265336860704) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617434119) (lf 140204310388927) (lf 9002947957855609290808) (lf 2617434119)) (node (lf 1324087980348203014) (lf 98967723868206) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 112713432342661) (lf 139652204838996) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 9445840926023005159432) (lf 17114587295) (lf 17114587295))) (node (node (lf 3154239499) (lf 3162391) (lf 3154239499) (lf 3154239499)) (node (lf 34637770711055) (lf 8855139800492854706200) (lf 34637770711055) (lf 34637770711055)) (node (lf 128656552321162) (lf 1130533258775068692) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040911047) (lf 9445669792535699652622) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 112160655638556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131955422757064) (lf 1153059505665212472) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523735143) (lf 9445615753738217619478) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286299) (lf 3473789) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 8855337970971087274030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5704851481) (lf 6124994647185017716744) (lf 5704851481) (lf 5704851481)) (node (lf 139104664461493) (lf 1099005860212703264) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9740205143286557491204) (lf 70926084087873) (lf 9445669822222513602628) (lf 9740205143286557491204)) (node (lf 1515687) (lf 138550545711156) (lf 1515687) (lf 1515687)) (node (lf 118210990497927) (lf 1130493675550572552) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 7674737324360576057356) (lf 843877) (lf 843877))) (node (node (lf 5570207763) (lf 3195173) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 94568200896536) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1153006726825377814) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241481) (lf 1098959680723746836) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782161559) (lf 3211609) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9297933719155262193694) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933397) (lf 1130534361642156102) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946281) (lf 747687700647411744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282651873428) (lf 100065759117336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 1098953083653980168) (lf 1810587) (lf 1810587)) (node (lf 13798732086115580952630) (lf 7305739405685070168100) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 1409359877) (lf 2089211) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 35736342749209) (lf 123155772080156) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 139650191573046) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 7674728314962298044424) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3195139) (lf 9445795924111591833670) (lf 11476787339)) (node (lf 15772000427) (lf 117661166649416) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1130512367516958732) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 882783596853854222) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3391797) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16308953267) (lf 9298077831044803428376) (lf 16308953267) (lf 16308953267)) (node (lf 6376005703) (lf 1130517866685792292) (lf 6376005703) (lf 6376005703)) (node (lf 110016382146554406048989228) (lf 9076861015148939018260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2214797335) (lf 3178857) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 5839151175) (lf 1130537662727225452) (lf 5839151175) (lf 5839151175)) (node (lf 16175177961) (lf 1044936275599491104) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11074183301) (lf 9335178535360133824700) (lf 9076734924254977064998) (lf 11074183301)) (node (lf 10773348927599370608644) (lf 138549069316126) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664705568800) (lf 131954818023496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6510338079) (lf 9076734907762302648328) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093893) (lf 3293449) (lf 9076861061328427384936) (lf 112710479093893)) (node (lf 11611234469) (lf 1835104) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 1130531059349127182) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 9445471634152094990350) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670533) (lf 3408193) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 9297933718055750565916) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 1130537658029604902) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 7674584207470803320854) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 3162487) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 1108007568553951382) (lf 9002641686692668473352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 1071965570347876384) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 9445881521099197104318) (lf 9076861034940148318264) (lf 10134560903)) (node (lf 12282355879) (lf 116559910174766) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 131956428636256) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838161) (lf 738667307118886924) (lf 8657838161) (lf 8657838161))) (node (node (lf 9961448981879698046982) (lf 3391773) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594852366) (lf 6715326495137909162008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710733) (lf 1153059503249293332) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 9003083042754686468110) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 3391821) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 9298113862040845713436) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1130531062973005892) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 9076734915458884042774) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 1549291054145536024) (lf 8781325793804024987656) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1135041812513980596) (lf 1108015258624950304) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1188989885655097348) (lf 141304359002305) (lf 9445777908613570691140) (lf 1188989885655097348)) (node (lf 1515685) (lf 112162400469046) (lf 1515685) (lf 1515685)) (node (lf 126457260597382) (lf 1130511267736879112) (lf 126457260597382) (lf 126457260597382)) (node (lf 1892581) (lf 8707800028486463782924) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3326245) (lf 12013707411) (lf 12013707411)) (node (lf 16174669997) (lf 95667712540696) (lf 16174669997) (lf 16174669997)) (node (lf 130305886871693) (lf 108862053597216) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 7231862348601457147924) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 3359067) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433429) (lf 1044949473161969744) (lf 7852433429) (lf 7852433429)) (node (lf 70926084186217) (lf 936838887815544864) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18144022421519) (lf 116558433779736) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 9371900851529957670964) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 7305649318299359805448) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 7305793448880598712356) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 155659) (lf 1144050111280365782) (lf 9002893903664964468772) (lf 155659)) (node (lf 86441664369572064459407374) (lf 138548666662936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 7305658325498614562824) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 141304224686273) (lf 8707800060372300988486) (lf 110511187370117)) (node (lf 15637717129) (lf 139650191573046) (lf 15637717129) (lf 15637717129)) (node (lf 4899528773) (lf 1130531058946473992) (lf 4899528773) (lf 4899528773)) (node (lf 1990891) (lf 9076861010750892507148) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3326247) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1974445) (lf 98966247473176) (lf 1974445) (lf 1974445)) (node (lf 130306960629957) (lf 129752774836256) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 3539291) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 105563719991326) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319253) (lf 1153059507275825232) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107241) (lf 882796790993436704) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630618117) (lf 114852675792889672658419772) (lf 9445777891021384646692) (lf 4630618117)) (node (lf 53330676293661) (lf 94568603549726) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 15101304989) (lf 9445615746041636225032) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3350935) (lf 8781695128555888640080) (lf 24740957888523)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 1153059502712422412) (lf 5436416009) (lf 5436416009)) (node (lf 15638241445) (lf 1152999578522615822) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 3178809) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 9298122867041077215256) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449698375) (lf 1130537657895387172) (lf 7449698375) (lf 7449698375)) (node (lf 130307900154029) (lf 936831191234117654) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188949) (lf 3342697) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845495992472) (lf 7084360466799689891884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426781003799) (lf 1153051257381847148) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248952553) (lf 1153022668266995744) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1006706695) (lf 115457138711704186097745982) (lf 7305793459875714990136) (lf 1006706695)) (node (lf 15369412773) (lf 105564659515436) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 9298113888429124780108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778271) (lf 8781713103371979554824) (lf 778271) (lf 778271))) (node (node (lf 918828891447050372) (lf 3260685) (lf 9076897092324469669996) (lf 918828891447050372)) (node (lf 11611185293) (lf 2080894) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249747592) (lf 1130494775867523092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798631) (lf 7674728318260832927758) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 7527091322972686172188) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 1130517868027969592) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 3449251) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 5839167561) (lf 8781289765007005958152) (lf 5839167561) (lf 5839167561)) (node (lf 68727329300533) (lf 1062963868517138464) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13355835527) (lf 70927023841345) (lf 9076689904751377694788) (lf 13355835527)) (node (lf 100617059360903) (lf 100067638165556) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 139654889193596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345474257) (lf 1098955282677235724) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95667109314694) (lf 3359007) (lf 95667109314694) (lf 95667109314694)) (node (lf 16040452263) (lf 86871619387416) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 1130512368188047382) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 9445408587055846572052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834835) (lf 3457359) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1130538759554515012) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 9076861016248450646038) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 139649654702126) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 828737101985218568) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 1153055653616320544) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 1144050110474928310) (lf 8560181053094384680996) (lf 1204357)) (node (lf 999886538786652302) (lf 95667980976156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 9298059833138968330294) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 9445480638052814864392) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 1157564759124345024) (lf 9445669823322025230406) (lf 1138699)) (node (lf 15637880969) (lf 123158187999296) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 1130537656016338952) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 6051207674188580175886) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3457325) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 140754333728800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 7674728321559367811092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405158271937331224) (lf 9298077834343338311710) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1098999269653364932) (lf 1130537662458789992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 1071947978161569824) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 9463472261) (lf 141304224719085) (lf 7674674288259443916838) (lf 9463472261)) (node (lf 10625756967207516225560) (lf 105563719991326) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 9002902895471056437256) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797112474035109892) (lf 3514795) (lf 9003074071839315427408) (lf 9887797112474035109892)) (node (lf 33538124849165) (lf 139651667968076) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 738675560569667598) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 3359035) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 9298239960631389061144) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 1130511269750145062) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091565) (lf 1098960780235374614) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3825410069) (lf 3408241) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 100067101294636) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 1153059509289091182) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 1071964470836232224) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543626759) (lf 141304358887647) (lf 7674737348549831868472) (lf 1543626759)) (node (lf 30239724199943) (lf 1409068) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940565910847266820) (lf 117661971955796) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101321375) (lf 9076870015751124008968) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3522835) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7084252369413516525592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1130517865612050452) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 8781541969884674048014) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 9298023790048298139676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 1130534360702631992) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 9076626829067826954262) (lf 7584210991) (lf 7584210991))) (node (node (lf 237595) (lf 3391869) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 5839069209) (lf 8707529810309797806088) (lf 5839069209) (lf 5839069209)) (node (lf 139104664576181) (lf 1153035862406725664) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7305658333200028598407) (lf 70926889525345) (lf 8781587035567761784900) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 123157382692916) (lf 12416508069) (lf 12416508069)) (node (lf 5839069255) (lf 1130481580922486792) (lf 5839069255) (lf 5839069255)) (node (lf 1153045214564942032) (lf 7674584201973245181964) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1204243) (lf 3490079) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 7527046284777389129752) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 1130534358420930582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 891794094777696276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771796639890) (lf 1130531063107223622) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144046262788341934) (lf 9076897045045469675542) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 121506572181645) (lf 94568200896536) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1044909887320227848) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390070) (lf 7674593222366639472676) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 80273610948740) (lf 1040507) (lf 9445624768634053771300) (lf 80273610948740)) (node (lf 18144022470681) (lf 109961632350236) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341855) (lf 131953610063926) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 8707691939896383438856) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597722763) (lf 1157563658807279808) (lf 9445777909713082318918) (lf 9597722763)) (node (lf 10994736874783114616842) (lf 139650862661696) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729259986953) (lf 1130484879725854732) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 738668406630514702) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3457327) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 7896125281440327368728) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 891802896575283236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 8560226080294565445652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677910037) (lf 3195235) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 131951999451166) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 1071986464089030764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952559) (lf 882806686598234144) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 10000375941) (lf 9445872513900345131196) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 1315106070263595045) (lf 123155906297886) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806492703664705601592) (lf 139650862661696) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338135) (lf 8707800026287440527368) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3211529) (lf 9445831958406169002064) (lf 112710479093899)) (node (lf 11068532865973856059428) (lf 139652204838996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 1130504671069667342) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3522875) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 86871887822876) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1062940781927301158) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 6789140491931134230550) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825410057) (lf 3539315) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 105564659515436) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 7305541231908302716936) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 936857579513495584) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764917767) (lf 9445881521099734106334) (lf 9076734934150581715000) (lf 4764917767)) (node (lf 1324114369164197927) (lf 100067235512366) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 125908377215173) (lf 131955757547606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 6051171644292049518604) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750407) (lf 3277079) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 85772107743256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 8781695092272004923406) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238650327059) (lf 3260743) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 131956429430988) (lf 1130512371275055172) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523735087) (lf 7674737329858134196246) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302683) (lf 3506557) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 9371846805035894243374) (lf 1548349) (lf 1548349)) (node (lf 6510157849) (lf 7231799291609604079624) (lf 6510157849) (lf 6510157849)) (node (lf 139104664330421) (lf 1108013059601661984) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1188989884648439812) (lf 14167680482238421401696) (lf 8707908145663846449220) (lf 1188989884648439812)) (node (lf 1368201) (lf 139650057355316) (lf 1368201) (lf 1368201)) (node (lf 127008023044231) (lf 1130494775062216712) (lf 127008023044231) (lf 127008023044231)) (node (lf 942181) (lf 8560181039900245147660) (lf 942181) (lf 942181))) (node (node (lf 3422740499) (lf 3227941) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 9297933715856727310360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1153059503383511062) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145161) (lf 1107966880112705556) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488019) (lf 3277145) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820741) (lf 1130537660177088582) (lf 6241820741) (lf 6241820741)) (node (lf 62129856946257) (lf 828752495148040224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651873420) (lf 105563317338136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 109963242962996) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 1107960283042938888) (lf 1827027) (lf 1827027)) (node (lf 113039213249465437307715638) (lf 7674674287159932289060) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 2483101701) (lf 2056435) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 53328528793625) (lf 131951865233436) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3219847) (lf 9445804931310846591046) (lf 13624270987)) (node (lf 11745452171) (lf 123158724870216) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1130531059214909452) (lf 7047028805) (lf 7047028805)) (node (lf 6778560549) (lf 936826793187606542) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3424565) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089971177462849682) (lf 7896161310237346398232) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449747527) (lf 1130531060825522212) (lf 7449747527) (lf 7449747527)) (node (lf 139104396091627) (lf 9445795896623801139220) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 31337759301641) (lf 3211625) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 6641611587432091074604) (lf 12953526453) (lf 12953526453)) (node (lf 7986667591) (lf 1108015258624950299) (lf 7986667591) (lf 7986667591)) (node (lf 141303419347153) (lf 1062950674377408544) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 13221666949) (lf 2089087) (lf 9445669805729839185958) (lf 13221666949)) (node (lf 12148121765) (lf 139648580960286) (lf 12148121765) (lf 12148121765)) (node (lf 11806492703664571351072) (lf 9372026963314640552008) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 778327) (lf 9445669789237164769288) (lf 778327) (lf 778327))) (node (node (lf 112711552835717) (lf 3326217) (lf 9445831971600308535400) (lf 112711552835717)) (node (lf 11611234445) (lf 1966192) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 1062934733740933134) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 8781397854696597929998) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136348821) (lf 3473729) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 7527055294175667142684) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1130538757541249062) (lf 6510223433) (lf 6510223433)) (node (lf 8855504637150434525356) (lf 8560027923010472411158) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 9298059827641410191404) (lf 2056381) (lf 2056381)) (node (lf 1108003719927611542) (lf 9076428662987640897544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16309182643) (lf 1098987168514752544) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208302727) (lf 9408965512754617893054) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 11745419399) (lf 131953073193006) (lf 11745419399) (lf 11745419399)) (node (lf 125907840311429) (lf 138553498501216) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510223393) (lf 891789696731185164) (lf 6510223393) (lf 6510223393))) (node (node (lf 96217938911371) (lf 3440925) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 7084261376612771282968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 1130493676490096662) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 9076870019049658892302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517438318590189256710) (lf 3457357) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 9371900838335818137628) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1062957274601717828) (lf 7718215763) (lf 7718215763)) (node (lf 132507192058031) (lf 9445669796933746163734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888187405) (lf 3408255) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1549291054011318296) (lf 9076473698983914684424) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1135041812513849524) (lf 1099009158747635744) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10268778631) (lf 141304358904033) (lf 9003074065242245660740) (lf 10268778631)) (node (lf 1351817) (lf 116560447045686) (lf 1351817) (lf 1351817)) (node (lf 1035945575462789254) (lf 891797947497889800) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925349) (lf 8781587004781436207116) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3162407) (lf 14161191059) (lf 14161191059)) (node (lf 1581231) (lf 9297942723055982067736) (lf 1581231) (lf 1581231)) (node (lf 121510062301381) (lf 138001997414432) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 3391835) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1130531063778312272) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1044925280483049504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86440483642843358226989070) (lf 117657945423896) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091037) (lf 131953475846196) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 7674584199774221926408) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 7674728330355460833316) (lf 140204310323415) (lf 140204310323415)))))))
set_option maxRecDepth 524288 in
private def p40484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2492932c6d310962022931c62d0879498626a8608a4bf202440383750b7549761b885ba83ef07540fb525b8c9e19aa92cc0970189495e0ed81d5018949562b387c09373272c4dc5253812e0392928c3390285493e4258766a49b0a6c00b524b93da27ac10d8a00a493026c26a524786be096a922c05908e1490e47c89bb935626ea920c31507a948fe12d923da21a22d291dc84f0ed948e603b88f591ea48de4e588b6a46b44344ce523392a2272445a4cd98026005407249d39aa20cac66c496d93a6271c4b650f9902a43e2918c03508d148be344881f0f76182211ed163047948b62038436a4570f7421c522993922542913c05d011948964f6821913ed488e4ff89f502b627b2413c81507ca209a910c6cb0df11ede40f87b6a43f1a4424d844c8f6f1edc304521d86561a4c014823aa4371a4424f86e8a43301541ae8259242f0e3447f89c9124d48563eb8838a42703ec0a25211899a183c275520f82de194c10a40cd8caa10ac42e40c981920034066511588464452906c62908a6143a905c81d0ca2200c42d520983a2103c0a88202a40f074420980db0409472620391c8a40b1f4c3e68688a4070fa438d882aa403198c8ffc43b23fb263c4c889408423075c108483b903a107c326888310b61b4c1f98625107647e637f814c89e319348fc44ed89da178c27851fb8c361c5487c51f9903a220c8fbc41f10b947d60e7857d03cd47ce317883a829b206c41c883b0f6a1aa43444147828e003c0a651f1807e11928f7c56d002647b62de85bb113f1b6423e489d8012227c44e51eb8e0a13528f4c09b09ee031a8f1c06b23c5479e331884723cb43b44c55191800246428f1c5b722f14786214885ea3bf1a9423151dd8d2608e28edc42510b147663d58558a3af1e643b645898b06162430451d58ae211a2451c6b90ef21baa44dc9271256226c45189bd1346474e3f986770dd146560009194a3a30c741ea51cf8d9e11fa8e6c31506f1472e01f8148a3930f7c21d51c7807e16340a443458d5e01041628345049947168cf8928a36b27244ce4005800a00048da838ca3870a9c18651c181f6062a8dfc3db21cf21ac873485f903a217a8dec9ab125546ee0208016a3731e8c2ab51b78aca18228dac11f234e24a28d9c5710bb546c6355850708c546be2579196a35b1aac283846aa3571e8c2aa51a9a3461ba28d3c9cb11a146962d78608a347467c4cf51a18d660104233494d931225328cfc9cb11e946763da880ca337195c2ee51998966465e367847c91fb00f41a48148914f229c47e40a383b6028a8cac6910dd2464e8ad844ea323176c870844ea31f26ac4bb5183813e0392473d18311cd442e45688ec92cf442c4b3518d8dfe1d9a8c5c6dd08f9462607d8184a30f152c33548e38c4e238a8c2c3fb03e9258e31c86130a5e198c4b1918393ba262a8c0c13d0256005a8bfc127026e005a8bec6870fb907d631681f4a2f718a42c851798db212028bbc96f0cc545d636e8480a2cf07548b351738dba09aa462c9bf118945960ea9164a2e327744b148d39356234a4d4c9bf135145be3da87da93d326fc4f4516d903620ea8b5c9cb129145a646e898c915b22b44b3490d93a224324b7d0f7131922ae455896ea2af07548ab51678c6245961f881f6a2c725344c488faa1c325244e58974923f18c487048df923e271c46f516182de07228abc63322ad216640e8858a2bf0004348844d22bb1ba48adc9491396267a8acc1d703b603928abc3ff03ed455637f873ca2a726b43c25151923e271c4e9514f8d9a1be28a6c6a30fba1a1437c514b8fba452633e8808a28f1a143438766a28b19f433f8766a28722bc4eb49db8da620224d6c9db13ba26b28a0d1230e2e27543c289b1915a26c2891c3e7224544fe87689cca27b205c322874b108544ee1c0913987920bda89bc0cf05ed439e40b874b21cd44d62688608a267206c1fe87391079446640a9118a26322cc21c512f927a23764e888dc921322cc21b42979136242414b512d82060842895c93d123b274448e5129817e0924167512782121f0c2c951258e2e0ae2891c61f0e2e20aa890c31521d30a641fa83d4935f073c30f81e6916743dc49e48a9902a0fa438b8785135a26bc45988a912c6273c41585e121d1447e1fb8131087944760fb81f307ee052288dc39d0391446630f8828a22f04e40e5511583ae05b410851138d461be2888c6af08d1443e479910d939223fa3b7d0e307511db63b686830edd03a6074801101d5250e4f38437116322c44a1491b9162246a4cac89b132a19ea882d105108d442e4d989e2a2130e74883c07f02e20722882c9e3122f26cc48b51038852106c44751018e9e0a543c282dd135a244e4ee8912a1ff03ec00b50fd83ae084a87dc5650b2543e63c2882b135e43de4e889cea1e3205c87850f5927643ce4ee88e6a1e3191c0e8874b082e211c10290ef93ca23be4c888eea1db27744ed50eb87720de2874c5e30a65439e2058645108e439621d90e393b6277449d50e183aa0304471c3fb03ed22be45788e2a1bf293c0558aaaa1bb150c86dc6390cc507d60ea813303e910fe343868303ae08440b7816d101910f60ea81f4875310fc1d4843ca1b3073c30983dd044e079a86bc1d10c7a102410150d58116072a869c4cf0a1943462a1853b1891433e1c484050879) (q (ReplayFast.packedGroup 6 0x1daa065c01501951bee80c87f5261e1bea97ed2fd20454c3e987931985163fda987d30f204206dc03d88bd1312241413c8fef2627012c923c6c7248d01f637f873e80f701ec000807ca61f1b3c13c8fef00964c9445b88bd139626244a48905125a4c4c7fb930f26314c4e99181b700961b3c350838d04b60c843619311203a3ffc3c39301895e1be2971c021089d1bee3fa9019264e1bec7f747e98dfe1daa37dd00d0d92013435093131fee1bec00c8021003a4b247ff8f012602142c23585710fd24c7c9718470a63f166c2d08f3d260706ec8e047e9809a0d5c1b893051e7a241c2d081a112724c7a37dc6c9009a01dc45b88bf117a272c49c8989132e256c4828471260a0964168930320421fa433d86fb0ea64074994c7870d961daa981c6c904b20b449815313a01a1b24026923f1e7a4c4c00c801d25923c0498080fb036e01ec45f88bd127226244ad890508e24c142cd83571016063c00b842b012e4b9a989c6c9009a01dc45b88bf117a272c49c8989132e256c482930504b20d7c1689312a64f09e480c5313a0424c0e36693030d0e1eb433d8753203a1e1c3b552dfa5be1cea984c7b5105e1f6a3fad01920364c2413c8fef00961fd47fb9325116e272c4a49313232e12bc7ff8021089e113496e857b261e15c4273901f1e024084737834306ca00dc79e81bb24f54c963678d1d1a3601ec03b81a1035a006401092c91e7a3c047ff84af0d4a11a4233847f0aca162c27d93178b6a1822989c04b116e22f44e589891292241412d86c72042465c2578fff261f008422792dd0af64c4480f83431e011fd6987804b036e01ec45b89cb129222f44c48905125a1fd479e931306be40842db931aa62706dc025825b071a30343638321095e40849888ffe8feb012c0db807b116e272c4a488bd131222d44e488d5125a22fc49c897b06ba1fd2987c04b036e01ec45b89cb129222f44c48905125a1b3c1ab931304b60e3479e86c70642408498b9311261d4c8e1ab835d26364c862db8f3ca63f25ec2ed531d91ba23a298dc6cf08fe203425787b51ffe4c5480f53199ffe12bc23e5237a46e252298bc47f02ea2c52989c357036e012403d88b7117e22f445a89cb127226244e4894912f624b446a87f5871e0e3419093128fe31fd433c87f0a62b008496e5313809206dc1c1807126263ffc98890210b4617740b182211ef94c4e0a784af03922c52988c021089e4b742b8901f0d46203a987c4af1ffd4c36363836504b54c2e75881fd1ef94c260759018a60f40742958eb0a60b1b2412d523f833e0d7491f807aa6071b2412d847106ae166c40640eb851603aa980d00d009a408497d92e392a2272445a92e2a5ff212c364926510161a1c2cd876908e20b444ac92f104b103ae806827901d54bf63308f7c81d73fbc7fb81b7009a1b2403d88bf1272256c23885a11e7a22f44c4890504b20b4412d83570b364bec81092fd1d62039c07580150412082c0c58aa30d9a0b4437b8abf087e1d3c3b5901ca5fb3df4168804d019e14ac06d901d0ee2212c42a90230ce24b9c3308a36a5f71b142cf8470a5f310ac32a8210a5ef269437452f5a42e4ac215fc2cb057e0f52979c343029105760cd835d02ba4ab412d52f193122412977c6d3109649943438768a5db0b3428580c6a5d71a3437452e78d9212547588d1b1efa084c0d9865500f622fc45e89391312256c482847104b214ac2cf82d125cd4ba60348fef00d64034364805d1bfe12540318eb102fe0114213842b1efa06cc03d88bf1272256c238852b0b3e4b9e80e90210ee31b4c40886870ee14b96914899ca5c701ec970c1b31ef94b7e34387daa5bb1a6c2bc844ea5b720cc1ea52d9957e1d2c56352d7896248c22e0c3210fc116fe2df85f70b814b56036918aa5a715942de52d18f6a1abc34452cf8af6113a966c04902c2000c03c52cb86ca4ac2964c01f003639ba963c47102be4aac4ab52c58d8a16a423852c3a53a0134960c9a5257f01e495ec98911790dfe36c806108fd0df61be83c106fd4aee0179272a5730d7c12d92350dd5232e4df88caa56f003c0058184a56b002c0c352b384b248f403c52b18d7e015412d52af81e206541ae825b02c24ab648192ab9356235a1aac06708f90d461aa83b906a14aa631092a78c9619aa952c16f0ca616f25f8c1330c5a164a5d5c4b90d4a1be25d3cbab17e20fa45d34bab87be0f641ed8baa9dd717cc2f6842510b506360db81ad1dd506260c6801303111f9607d81428fbf188433547458fca1a043ef47418e8a19fc3a052a393aa243e4d9890ea54307cc07d911ca53f19ac326888f0ce124464a28910a53b1af4374529b8d66093294cc5850c11273e16e89cf13a2245294bc09701854a563da87dca5271ed4948c6af0fb94a3e1de83b70c9e084a946c36b06d20f52945c423084e09aa944c6b3049a04a409f8017016e11aa943c42106ed4a1607d8186a5071aac2858744a20b0b7440b9104a50324e44d3527f8d56455293ec025056608e293dc0fb029149e609f834ea4ef025c0735275812e038a939c097018d49c640e881b112149be3de831e901f1ed43f0480b90161a14407512d83ae44b430452638256498a936c6db04d549ae073829b012e0b3a339c6210c4611aa338c6730bda19c2934c9e7126f0ed44a28936a4cf0d9c4f08925938e) (ReplayFast.packedGroup 6 0x57c2db85b500d6408435d924723a61ba497586eb1fde0d5c33b901b0ee61b7413587ed27720bfc8f08869204620bc449415f9146166c6ff8ff7036e03ac780939b116a272446a88bd131224148e38f3d273a4eac3fa80f120423fbc1ab815f00da49b4172930aa38f47546ff48a39bfe03ac98393c125ce408435d88a3037603ec9e1806b04ea4c0c7f783570096096c4838939134e471a9e1c0eb25ce4084370900d098e4ba62cf8c3891474c1c6ff82751fde012c9e08dff25ce408478092e9201a01ac0d680eb0d764e6c96088bf1ffe24e44d386e925d61bac345868f20361dcc80f848108f61a1434186d5203a228c811882f0e76114c3ed53bf81d60b3428592830e7e20bc37f93a7a046228c80e52e9809a4bec919939aa5cf4f049838dff06e24e9c78081bb26060624022806b00d2018c974900d25ce3fba9d3d30727820dc46ff80eb274e403436c919d04ea407c7f7868f0d7e4e3602586e9271a4e6a9d3c1ad003a03ac02692c327361a3c9d3901f277e3fba9e0cf3d1bfe0684983804927863fbc9e0807aa78b44bc21a53c181d61afc45f88bd127226244d389050dd24b2c34790212782407a9e1c275260d4f0607593bf1fde1afc45f88bd127226244ad890525620d5c8ce86d9273240329dfc6db06de4672983c0eb0dc24c1c14853bd934a4eee4c488bd00f54b0601092c12435001668e8d1b0ae200141978589203d4ee617386ff04d61da41ab883f0fdd4ede3db8609276b040c2b75283859a4a0a9cec5a327394ece1729276a60f4c1c8bac06d22e94ec607f8608a533162c94c53a9807e03ac37492eb0d161a3c80d901f0f6a1634968846b0e461f6a983cdff1fee47560db80eb0dc24034263804d27523cf48ea9021260e3fbc9d3807aa3ab013407586bd036e4bec2cf895912a226244e489a5116a25cc374921b00f2176c3458fff00324752983d30720194ea66ff900d036e16849d4539d86c2067c8e989392739474e35d91d2a75f0b5c12c53ad8d1e1ba223fc6dd08fd4eae35f9346a6671c0c99953a981d61af46ff804d08e225444e488b500f50cfe01d833ea74f03ac35e88bf117a24e44c489a7120a096416892eb0dd6406c3b9874f203a1b4c3f453a5927222fc03d53a39096201a983d30706eb01a41ba926ca60f0b941739306867f03ac35e929d25d61a2c19f901aa7431aa4984539f8d7e096c483893923a7269c4e291d2a73b22fc46c92cc8feb01249cd87f52715471e90d86e91ffe1a3c80f8343238d4e6e00e81ad00f14e662d08470a72f01ac23d5395813618229c9c06709014e46347929ca61f1ed4357930ea49f1bfc927538fa2b64a72940c8bf25021b9a9c6d281117d4e2e078819702c11bee2d986faa033120c23e40eba0320a2c075538980d616dc23f53878b3611e29c2c055255d4dde3148592a64f1b3c9c140eba6ee406436780eb09064c9c9c1c06108f94e062c68468a64f37fc99380eb20321a942508ffea64f3fdc6ff9377270201ac79e819f264e3fbc1ae804b20321b3c07584830df21e4c80e86c304b623fc48189c9135622d446b84790b3605840018072a6b3012c3639358a7034ddc0758483232e40629bfc06d08f94df62e88b20a6f70d7c90b9246919327244645379802a03b29bbd00d01d6406424a828d1bfd4dd647f89c9116a01ca988c87f125f1934337492d93ba24bc1da47f591ae26ac45d40eba03203ac3fa828b00d601840368dff008a3fbc7fb8f3d033e0d7491f86750d8e1b0c810901d0f264c047ff802100f222dc45e89cb13122524482892d26214c063679300a6e706b42be85da8feb40643fa80eaa6e303040a2536b8f6a201a3fac28b0fea4dac7fb805d1e7a4dbe0d18a04a6d7020455147f59fee40340228dff0fea06dc13c8fef12aa4dac79e536d86420e429b5c063201a1b246ff804500f622fc45e89391312256c4828471260a166c1ab818925d24b9a4aac5a112a94da635086ff0f0e1cfa3fad00d008a0724034806302e605c47f78ff71bfe3ac49a290210d9a1b240c8880d0d0e01ec45e8989120a096429587f4a6cf1a1c3b553658d364d8e2bf844e92ab1b244aa936186ba4c129afc03101194d764a889c912e6176a9adc6cf096e11f29acd2470f5e16663f9932b120d16562ca85ef0b314d1602c9344a6af17b42dc40eb81d637fc1469018a6ab3c040d48f7ca6a706747be485390aa214c1095351836a3df24aad2f108e1232e4658954a69f18b40f9534d8cfe1daa9a5c5ff0bf216e29a4c675268f0d7412d433f8a1611aa19cc33f06720f529a2d2fb25e2491a990c35f06ba4c848105343929215ec4e589750bbd4d0637e871ca67f1ef41ea533d8b36202a99dc0f102c14ce616880e6a66f0d94962930525e34bc44ac53358a1213ec3045311836e012c366825b071a1b0c190901d26221e4c7ff93018d4a4c0237dc5ad0c1103ae80c80eb0df54cce17082c126630274152532582ea072298dc4f90c114c6602692fa81d719d4075931b204209e47f7804b264a22f44c4890504b60d7c98c531b8cea03ac13c8fef00964c9445b88bd139626244a4890504b60d5c145931b1fee16dc91f8f3ca65f4b8403d532d8b361202995c93913894c8e4208c1c932f272c4cb867aa63f1d3c63249bd939226f203ad23700e94c3e2c683430fc11fd680e82d10f26))) (q (ReplayFast.packedGroup 6 0x1fc60c0825d01d1084e2b285b882bf059400b40eb86421f92002c00526a203aa002c21302be1fd402e918b000a03ae8f38ff6800b1fd4109815f00ba03ac7f786bf12561fc47f7821302be1fd402e847b264203ac44d87f502be06e4780821300ba11ec0b4847d0cfa16d401a92d708ce005c26880048fe33fbc109815f0fea017423d932101d611f436a901d0cfa166c8f190210d7e491c9cf890711fe127c49c89c91ffe25ec4d389c5124e4b5c3f987f1071e15c433b883f108210bc2ec86e52046195c3b988949257023401a80311ffe3c0446cc49f11b1226e7ff849f2591084e0af87f512563fbc13d8ff7129206e407d80310dba084c07584b11ffe1a44241805d23c61204810859b0d761ba444d89a3071a26ac1908977236605224a4c15f12563fbc36e80eb09623ffc24187f500ba3c042bd92fd1292272c4ba9306925703ac35f821302be12c47ff869109061fd496491e32042346c01880fb251624ac2cd91910ae215e40a4901f06420d0c7fb889b071924ae3fa80fb02be00c410980eb09623ffc348848300ba062c3749195134615c44d5814912560c841ca838d1fed4a2e07591c78d22462635f88a304b5346e24180eb02be12c47ff86bf255d084e075815f09623ffc24187f500ba346c1ab91c71fde1b748b9808b0112478c24090210b6a1aec46c8f0101f6462400b928b01be084a979c0fb25e5471e241815f09623ffc07587f523c64084964835f1fee1afc1ab869100ba4c24780803101f64c0c2cd86e9134626ac4bb85db0ae215e48e353098906057c2588fff01d61afc46c52c981d61afc3fa815f03724abe46c8f008feb057c13b87f4a55b12c423e47f582be0a243fa51c7a5e6407a7bec5eb076a4b244c24f3d80aa4e2c95692b09cdf127c8e348d78b3611ea3fac15f1e7a3fbc02a833f00c203ac35f8ff70fea0d7424192b11202241c47f8903139624e44e489ab118625ec49388d70346127c1c7838d1ffe0c8401a9309255e058c0b08f0101de000c0038f7d044208642ec857108ca052c26b80af002e02dc7375309a612057a985c35d16151fd679e833f02be03ac7fb81a30fea3fbc35f835d2562241c49c897b134e486c3748fff0d1612c496b85710bb64c262cd85a306fe4082983d32d0bb54bf601591c6a5cf0184970c6d508f946d635d88a32595406e37f873a867f0cfc9aa815f25c23cf4075833f0322346c01880fb236a1a2c347868d0d22407c80d8fff0b1a051423591ad0a1644728dad2e11e7a03ec0af805d01d64034249926d067e06444a8c6bd12a246d494e52e1a6a60cfa890c42122414b264c88934a5830c840a448539272241a19fc33f01d6403435e815f0926214c0df81b91fee3cf42d0847112b2262448287f527563fba429c0eb201a124c19f86e124da2c5426091e701d6124c7fb934520424b044ce89c911fe4eac4298f3ca58303ac24986bd253a4e4497593a90d16407c80d86d30b1a4c249d352a18bde16e24a8c8ff12a2096c23883570b36062a936c15f04ee3fba932c5ef26ad0cfe19f91e78512057a8eac6d32745474e91a86e69d63036c573433fa01a0cfc86a80eb1bff124c5514d1da49a0f5219fcff71e0203ac35e87f51fde0cfc79e85a1255d0cfe07586bd1e02124c7fb87f51fde23647ff93452042346c7be88531392267437493910dd64bac345901f0ee6406c9df8e6f03be0cfc9a78ad690a7057c02e80eb0d7a23fc4a8825b04b211c41ab82d10b3606240c5801510a6039c75848539a36033c295901d10a61dc246cc02b2436456c8e3433f9efa057c01a80eb0d7a346c19f92eb1cde406c0ef91ad254227aa46ac63b23cd23460b087f32656236245ed247114748d437447f584ee057e6ff80eb095637fc4688fef009603ac4688fef0d7e23544518dff0fea3c040af8f3d0b5e16d48e98fff1a3a26944c488bd265d474e07592e12581057e3fa8f011bfe057c4688fef01d61afc0d092c11ffe474c37486eb25d61a2c34787732036407c9df92c900f222f44c4890525964c3c81051d39bfe06849de47f59bfe228c0af88d511a23fbc07586bf0b3606b49cd88bf127225ec4d389c50bba1ba437586570cee1dcc3fa8f3d0b6e40843f6883f10d2408c22288948feb37fc45188d11fde03ac0d6939b117e24e42cd897b26e6407c45e8989120a177496590210fea4bf2468c27502bd1fd60d087b501d600749cd87f501e222dc45f8357139624e4932894911a2269c80e86b9238e3ffc8e9901b0d1a1dd437351d38d5e4c24417857125260c8408f51c78d224b3a46ac8a30b3637fc07586e1201a131c35e804d08e225644a889891392269445a93912736407c780929d24361a2c7ff803f2701057e451859b1bfe03ac7fb81b7238e057c022804b0092011c7f78f3d1d621b742db82e5204209ac1ab93a523a5057e7fb91c71bfe06dc07588a302be23542d785b70b6a408435d92c11ffe4ef468ec03f01d6347468d86e925d61a2c347901b203e163423591ad263523567fb91c701d61b8446a806d0521235645180eb1fee471c6ff8f3d273a408436c815f036e23548ea86750d721afc376901d1fde1dcc173826b10061db28eac0eb25824ea47ff48d59bfe06dc9de415f9fee471c6ff81b701d6228c2cd8f01273622fc45e8939131225ec4d389c5120a4dcc2ee901f0cae) (q (ReplayFast.packedGroup 6 0x1974412887695bb4d1475d86ed0ee61dec3c08eb7224a3af24fdc357231246cc347868d0da63ae475a86ff25a10cfe35f80830116022424184b11d5a236490d8e89134603ec8de818b06ae471c8ca857102923a5c19081b507190356518800501aa3ce41448083090612c48bc8f3481ab28c4041808b090600144fd833f24da00147748add00a2001406a818b06ae3bf412d40d580a2001407780fb1dfa035412c4feb88563bfe32a90fc81ab0144002852101a92a7e8028a9f201503567fe8eff0d2200ac374899f01aa227277ed10d133a14847fe8e598d221ba219fc9fb067e28c4002926d0512001491080051dd22b74041808b0906001472c8357031603ec77e8521240d3966028918904b63964347910d133a148437690130ee61e04941882f202d3bf60458a049cb301448c4868d0a4240424fdc33f051228c4041808b090612c44fd8feb1ff23fcc02886911cb203ec0c58ef986ae462272ccff90d7e4bf24fdc00513f639640da8f7e9cb339640da8f749cb301440d78ef9238e0d5c0c580fb1cb13be677c8efd06ae47024fdc00513f639b2782c6230a1927ee4fd8f038a4a120436a8ff093f71afc02889fb0d22471c46c88bd06ae062c07d91e31e0927ee02889fa9df3462477c868f200d27ee78190070d1e46241ab818b01f627ec77e4f039df20d7c8f190089df31afc8c4825b0d161a348869003133a0b3437687730ef61e04802900b0dfe20bc39e433f851228c4002833f1df2488277dc99d25393be60458a05036a480a774c5211fd90cfe1448a310106022c044800509620cfa736c52509021b548124e5d86ae062a4fdc595200e15f44fe433f93f6396407d833f2509396672c8ee9036a3bea72cc1af03523dda4fdc9fb030e0cfe0c580170846478c87e833f0bf2028a4fdc0ef01f6040c73689fb1df2396478180510122009c92a49fb9cda15ec4fe85910c4218a450089fb0cbe3972736cf791cda3bf40ef865f13d6479c5004a3184ee28c28a0c02724152a7e3da91d4946328c48c89141153e3a3c1448eab13f2066c74b4a31a51645048c88005051228c2961c3b707013cee01a86a508cd2b7635f86c9201d29ee0fe8adc9463148479d8f7b1fea3fb40fe835d14624bfc53d4f4187e210f254fc28d251645040c89191000a2a7c74792c31d652a7e94591412322001479c920303fa3d0454f52ff88460832790cf211ef54bf67f98efb11b23fe2978c317020d4b5e3c786f8a59318c40f95255a4aa482a963c5910bfe143a7a0d2b314613cfe2fc866a9e73148479d4f3786ba29ea79acf3f1e6e3ce47a08f350d22014445e52c39d5e015c2d086bd08e2255c8c785dd0cbe3a5a95cc46708ca1abc2c946ed8dda19d437552b38c9e083a790c5a11e412a7e54f85210cbe3dea957c58d22214a2e030847aa4fb30e40ad8c0ca39f01848e7518b8caa08528a0c28d000a462c0309140a4db1484807525f89a2028a68bcd171a321822004d2ab001144ee210913a89c3138422652559132251a72ec4e11cb949468ad921489f7026c27d91eaa3274854348802b232548862908ff4a42b1a443735211a5e24032907c6a10df1482e270921ea40f06bc77f52038a423dea8fdc6ab08cd47de8a38806a3eb451491051f38c9e43f28c8d1911545479e31381f2a367148428f8eb6a3230a3402e918b88f64504002517391a600228a0c4a5091a403a899c0d11139449636992fea247184c8fa511d8db6497a88cc057258d057635f815ca1af1afc95c49dd80964aca4e8c4972585272e40a91fa9393075488e49c7902a450245ec6bf11792706025937a92ab01644aa49bf87d244924dbc493272126d61af9358936701549a449ab80b24cda4cdc05926c1266607e925093232054901498f9036485241dc83b09e1262629d921083cf073c0f341ff83a207fa102c1d1040920b640a882c83d3073c0f441eb839e07aa103c1d1040d080e0e88202840307441004849902e2122422c8171089210e40b8842930f20548914829902a20a2415c8151055211e40b8846928b127c97e40f9928a03e2472c94511c924ce4c8893292c326444c749399322258245fc939117d22964c488a492f326244bc4959931225624afc9b312bd260e4e389829143271c450493193a224c2466c9d1119925764e8895c926b277449a492193ba24824c2c9ab138123c64df88f09187272c4614899939222623d9c9b70f65260e4da87b28cf7266c33d4981933219ea2f5c9870bd525fe4c085ea92fb260c2f5493592fa17aa499c9850bd524c64bf85ea876b24d41da48cf92660ed2466c931076903e646780f89143233407c40099142002244cc899001122964528008a0471a1c39e502183aa4d3a80fc6d508f14076313925aa01b01649824fff892a4c627fbc81f24a93fbe34c927c9e03075c9074d1b903647ca4d3c647240d25ee40e91f691c70754471410783b2041a3e0c81f0f81215e40e885690b7207442d485d903a21724bbc22121ad07c60ea81f083e707540f941f983aa07e2385c8210e1520e640d8838906f206c41b4835903620d2107c1d7041d08560eb8214841b075c106483d903620f24bac3eb2231252636c93889257109490540cd903a0332483c06d22e523fe31791329137014c02c8ea88feb140c233433f87920f0c1bc4005800a403419f805924d9) (ReplayFast.packedGroup 6 0x3f7275ec9a50dd93aee2fb866a9d7300b434f92cf06563ace4a788a704753abe2d793169d530cac90e91c507213a5e2d0848d08e1056636592d68237046c0ac4cb18a42426a0aec9fb0b424d7208dc11b02ba3c74146828904fe42f482e902b0d7e48748d18eb2953b08ec81549578d7e0b2e90e86932351046e241811b1db201440ae8f1d051a42f424986bf21360184144827f20ba40ac90e88f3221a096416b92e121890576018811b1db205747b3805d037203ec165909b00a60234241828d04ee09fc85e904520561a4c4a842cb80ba0b2a371d19f04750b2e08d808d090612c425b8277217a3a5c822415d9fba3ae40ae909b0b42053c2df82cb2162046c76c81fd033a124c35e89fb2232254c4ab8959000645ac8c789a5153a12ec8408691089a135c371919b0aad1b8e3b986e282bb0b2c858811b1db207f40278031096a0a3413b828904fe42f4822905d20564eac1ae815d0d2624040019189233e127c11d9081065a4abc86342cb85963ae228ec06126b50b2e252865f02363b640fe819d029e14740df905d04ee022c75d904482370a3485e8eaf2102127c75e8eaf210209fc815828d217a0b2c74380250d260a2482e827702363aa4658803121621dcc78e921d11f625342268ee989ae155275eceaf2102120c044811a9d5f09fc815828d217a1a4c757828920ba09dc822805b1d7a120c04584b121363acc02c9189133a0d747368f67002a254275ec03504fe40ac14690bd05963a1c01286930512417413b904500b6023475e8f1d255e06e48638f67065a015411d910f27553af6144905d051a42f402d8277208a00d4046819104fe40ac3498eaf1b4a3684195921d11f2467c8de899f071a3acc372835d094a124c3b98f672162426c2aa855908f613fc279864b2349046e08d8eb9851a42f2757c6bf02b309dc822411b82b20b2c74380271d7206440778eaf1e3a25142bd894b11a6046c0ef8fdc9d5f3ae40df905d04ee3abc8224eb980b602341468277217a411416581590d7e3a1c00a8eb3133e26748b58e6d2282426c25a90b082b30b2c7438277208a1afc0ac90b1228245ac4cf8eb282b30b2c7438277051209fc81580250d26411482e805b1d7a12d4045909b00b23ae40ac89511ecd3af634986bf011a3abc78e91a924393abe0dc8f6700aa0d748e34cb1804a1a4c82286bf20ba32c490a90b1133e26748b5919f089a113c90e8239047615c478e80ab064200c475780150292022c0dc8f671d770df479b4eaf8062016c736909b096a023400b8123142d0b2e0178097059642c47578277051209fc822902b0d7e3aec840849b1d793aee25286930d7e417402d86e7133e26744d1919f1cda46f490e909b1e3a12c4957808d218e06440dc832d071a0d747b34ead82620fdc318843c8597025c02d8eb5218a1ae40178ebb04fe3ab48158ee92102140c95d925908ca005c16592629dd3127c75ec02d0d261b9c4cf916b233e113411c84d7054e4aea75dc09700b6120c25a84bb2136420475c8e6d2766411275cc6911df53ab604b805b04ee411435f8eb909063ab425d909b210239b44ce8e589d73016c04b8eb5218a1de48648773005e1afc04685590aaa039407386650a060ba484082110372236478e4eb585da039a759c27f20561a4c3744ead80b612d475690b09d5f016c756c77b218a3aae17692769d5300cc018802f20563c747439141129e229c90e828920b93a5e04490811db2014434886bf051241748e388d90dd20d7478e899f1ece06e48b5919f01f609fc8158e8f805a113c11d857125813a2635f82589247233449183668a2f012c9cd45118a2217c428b4e5da21a39b480680151cb905663648059221a48a4736900d08e2023c0ac88989cdb1b2402c910d2672096272bcab9157a32ce2e28ab284d70bd436b826a996349448a049fb80ae4e62381c3d505870b0c38189fa9137168444d4caf862a0d2a656c5cd15712c2618e8ff695bb168c3f94a9f8b1a11aa518c6830e7527fe38389fb81320a924f4d15b0dc5025613b809493431b4c8fb493189be487a44dc1a313fd21de29e8abe90ab10941ea48258c4a20d228eca01256627b2284c055275513ee9a18944867f1b542404095851a025206ac6210b2102565188005012a3acc290900f1d66020c7364095812a0a24518848301aa3aa475580550d7e4eac1ae890512b2462424186911d5a12c49cc8eae81ab0254518800501aa3ba40418f0281ab0a2406a833f05123fcc3488083090646d47fd852122f23fd219fc6bf009e022c24193ab06ba44344ce814f0346486c19f837d2012168c584433f8dd21bb434786910ef61e0454f900681ab0a2404584b126de488204ac2891462001406a8e8f1d523acc755833f1d5e226c26080951cae0a24755833f1d5e1afc6598caf0106022c0448483268a3aec4fd818b03122b7400a810102062674886825905a246cc27d877110aa195415f86090a12031a04ac2891d560cfc75786bf090602547568691228222f44a3916b1d7644344cf82590dda0b448d987730efe1b4c3f48eb4812b0a24755833f1d5e1afc6568cb10106022c24193451d7627ec0c580ef01f63a240d7802313ea0d6c1ac8add133e26744d0889d221a48a44f480950126096423882d10a3e46cc28e859d0ee20b7441f884b122a3af446689310f02)))) (q (q (ReplayFast.packedGroup 6 0x7426c868b0d4e401425190bc89b300e445d91bd085e046c72581ab26da0932086c30501eb3c7408d8e4b045e41740d5932d208a007476c8047153a19d408690b100e622dc45a92bd233e44344d2825904b60b4416982d506b2079418682a701ea409481541e5a016046c72587730f2642f425486ec81eb046c7258f1d003a08bc82e8ed9008e06ac03988b71186367c6d182a7058e3a1c04880b1015a227426c84e303ca03d449b85230bd5043654e86751e3a046c725822f20ba06ac9969045003a3b640238d9f1b4644cc809807913ba22dc45a88bb05a20b4c16a88c3233e44348c7830d04b60a9c1ac902520560b1c11f8e87012202b444e81e503be042c086892d14d229c449d843b10ea177a812c32b0469404e78e91330236392c117905d003a3b6496b90bd202622dc45a8281233e4434815938906560b448124a9d9e3a046c725822f20ba06ac00e8ed9008e01cc9969045153a42f435f8f1d0236392c117905d0356007476c8047116a4af488689a527563d9c9c589d121354e2e80586d500d640643744a9d953a42c478e91330236392c117905d003a3b6480988b7116a467c886938105a24e22809c11b1c96011c8095389a65a411408d8e4b1db2011c12c82550d920d7484d8f6709664712899c79920152a7678e811b1c9608bc82e81ab265a411400e8ed9008e402c03992bd134a2a743b98793217a1afc25486e6953b046c72584a7045e417499690450236392c78e801d1db2011c0d58073116a443445b919f226642f49c082d104aa45ac290909b259e42042578a8905020e1454e5381861a0a041538239205544ce08d8e4b1e3a00749969045045e417476c8047035601cc95e89a50d7e12a4374422f8236392c78e801d265a411476c8047051642f435f84ab0a2e22dc45a92bd233e44344d28e8905a208bc85893750dce1dcc3c090c9088a4e02117c11b1c963c7400e828b217a4cb482284ab0a2e22dc8cf8ed9008e22d48868e8905a2402c3cc8fdd2702046c725801d051642f499690450956145c45b8ed9008e22d48868e891176463c45c88f1035a10bc22290c90cc2177c118822f021a44ca9c0c30d04fa0a9c8ee902aa6ff1ba49bac69304fa40aa983c6b3260d4dce248848b216242049b7c79117554d8e47a823a9d1f1a7c74753618ca643f29aec11b1c9600842b884a1089d4d6e1ea93598f720c7a9abc0370b1a005c23580b702954d5637c8cb1895e32c29a9d1bd071940168028ff52055401634586b30d6240148404b298a762ca29a8c03b08c94d3e2da84809d7b006c75e53498d6601042355347813647aa75ec077257a3af2940c69325011c1e38382a4a65b4cb413c90bca65b402c36b8ed90236392c99693470906125c9bf909aa68f046c725804704da40ac9a1c01f00ed4ce60108078a65b4cb499bc26d20554cb680586d70d26449484d806d20324af44d2932d265f1dcc376532da0160b9c08d8e4b0dae1a4c00f88b7233e08ec190827520ba44648639125213601b445d918f25814c5e07f856ea583402c08d8e4b09021dac2cd86870cfe06dc2ed85710fc1449695e89a50236392c24b929ca18b1a1c33f87e0a017402c960811b1c96269495e9124a0174314960900b217a4c5c81586930d721ba2995c01b00ed4c86936931b8036011c03b531981f60d040a45317a62e4af44d292c1218a402c85e86b90dd6046c72590c504da41140259317116a443480590bd0e9e3a2298bd2c12613046c7259125a24a01ea983c04108d14c16024801b25ff269497ed2bd00ed4bde00d86b90ef64a069408076a5af046c2558e4aa583046c725900b095642f2941c4f30c1149b695e92f6a4ab06dc03d5203895a480a928c19300f1488613e901720b9487e35284b92405482e01f92aea40700ec3fa497d89de257c4be51b38236129c72542858236392c00f8285205546be03691aea2330cb490150138236392c8098072a017431408d8e4b234a4464743801b051609e482e90450d86402c24191b31db20b5c12c8905257a01cc295819f21363d9c8e2c06b232d46ce08d8e4b2366426c80384a7216146ce08d84951c95402e8628279208a0a2c82e811b1c964464743801b234a46cc85887a92016471476c52078d3e11328e2d0c50d86046c7258077247e22d47b3910d04b20b443a7875701d22b0c105820910bd401e3679006a0171b0c00d900aa367431413c9045050240ac08d8e4b22323a1c00d91c52022147c8d952038d3a08ea8fbd12500f14716241811b1c964464743801b234a431403b88b722d613848e2908089c31a7c27051c5895e147c84d51c1899e1c2a8dac31506f546ce84d8ed90d9e0d528d4d1c50719469608d8e4b0096466e13c9044a32b12cc84d51918d860962892c1b31fb94466145905d202e431413c90450d86046c725804b050240ac145905d224a09647f982d105ae3d9c88c8ed8a24b046c725801f26e944660319276a04b470c11a50178236392c809c1b11fb94046361804b20170b5c03b9009a47a0962803c4b306a940169b190c6a00712bc23341998236392c0cc8fdc9ff7226446080b09ff3016c04b8e6c9feb00ac195823a9fe701549a34efd805a122477e823a9fe31b8c4cf4fed862a10841bd4f398bda16f279bc67d08f93cd609c90fa9e0705a40834efda33e267c94e4efb8cbe) (q (ReplayFast.packedGroup 6 0x148c08d8e4b1db2011c1899081004201dc95e89a5116e45ac9969045201606447ee92dd218e233c485935d0f2a29ec1ad8359196242f42188793046110c6291811b1c963b6402383132102008403b88b911e222dc8b592dd218e233c07a80fb26ba242c3ca932d208a4af44d28cb1217a22ec8c788b5221a1b24128909b271201ac858865f045a17740fd859b031d08c6805932d208a0c4c84085230236392c76c8047004201dc95e89a5196242f436588b722d64b7486388cf089e15cc45c88f1116a48a488680f50212367c6d1825905a608c432f85c5216211c48ca9112846308b411880d108622282658c6bf243529ee291811b1c963b6402383132102008403b88b7119e032c45a910d233e4cb4822900b04aa471c219c2d1217a1e4c9c043918236072482e932d208a3d9c1ae811b1c96067c0868ed91fba083453d410da0ba046c725932d208a04347ee81b108660e449858f66872310cc0868ed920160614213842b0722426c29091d721610e46086811b1c9641747ee81b1086603d407d80cb0a463b6402383132102008403b88bb231e01ac0c5859b07221772219c11b1c96148c76c8047062642040108077116a4434996904520160d5c210842504b61afc85e87930ed9043608d81c90322032c82e85230236392c76c8047062642040108077117223c445a910d116e45ac07a932d208a402c07d8fdd25ba431c467890b26ba0e443ca8231045a10cc0fd90c905d61e5c086885106ae096c8e386b7217a1da43518a9d8d0e1f823cac0f503ba32c40a5410da01608c421990c905d604321c8d00b0cae197c33090b121921e54428889481974174291811b1c963b6402383132102008403b88b911e2402c2178fdd03620e44201841b083e032c0ee82310cbe198485890c90f2a1db20c2c0f501f6148c08d8e4b1db2011c1899081004201dc45a9229265a41140c2818900d6166c84d86c908e1032e08d8e4b0a463b6402383132102008403b88b722d6032c96e90c6819710bc07a890b019640ac01e86b1060a0932065c90b0a46046c7258ed9008e0c4c840802100ee22dc8b588cf089e113430a80f526ba06c445c88f1233e367c6d1823904760f8419180cb045608c431e81fd1ece03ec0a580370ae63a1c26d82a91ef9032e153890b0236392c18990810042148c76c804700ee22dc8b588cf089a135c07a935d196202ac0a580cb1d0d242e46785230236392c76c8047062642040108077116e467c54e80f48723046c725905d1fba06c421785231db2011c1899081004201dc45c88f1116e467c8b580f512160e4407d86570462077496e90c7119e4d74658814b153b0c8454e4cb18236392c18990810042148c76c804700ee22dc8b5844d233e03d401e803720563a1c0558238872303d448580fb029e046c725905d1fba06c421785231db2011c1899081004201dc45d91bd117223c445b916b2016233c227844d071e135c1c881dd07e208c4223865f0f2e155c85848cf8626420434f869120560a0485e4391a65a41141ac835b062642042b985710a46046c7258ed9008e008403b88bb237a22dc8cf80f50212367c6d183910642052c01e803720563a1c11c82a9055e0244450c8cf1142227254ec23b069240aa485cfdd20ba4cb48228ed91ece0df4106835d03fa28b2291c11b1c960c4c250908089c71a4c00f86bf008e22dc45a919f221a477411d8e8904b60c441f082d305aa24b448582b886270c4c7438523217a487c85891b309c5148e08d8e4b0956138e984932d208a046c7258ed9008e22d495e910d134a2a7485e86bf0956138c12d93750a46417254ec8bb231e0c4c74380f5007e3b64805811b1c961b2c352921f216246cc290909b095e11a42b8919708f201ac2cd8f670342176a271d2bd134a4cb4822811b1c961afc25586e8862703d401f932d208a3b6408d8e4b062642f435f84e3255e431c34784ab2641138e99690450236392c18990bd0d7e3b64241931b116a4434023825b257a269429184e320b9162e34293668a474cb482286bf01ea00fc1ae8f670dd203ec34586930d1e40ac86383490b1a09349a4891f0295138e99690450236392c76c8313217a1afc98d92bd134a4dfa189ced9062612e465890b0862703d408d8e4b09c6426c24a932d208a1b243528ed90122006c01f8109008e367c6d1846709ae4c6c45b88b5118622748869229016202bc12c900d13f611c41f382d305aa0c4c2ce88a1119d138e35280f520161b2c01f84af08d2161427185f9232e11e403585bc89c703d4352803f095e11a42c5900320161b2c0528da51b42144c94c879108f2192c2ac44d9803a1284967422f927610ea086c851085903d678e811b1c9608bc82e81ab265a007476c804701ea043427190b100e622dc8b58a9d217a0a442919081228213647434a9d8236392c00e8047035601cc95e89a503ca22dc8cf900b0d960a04815832b04761a2c34f93552101148e08d8e4b1e3a0074117905d1db2011c0d58073117646f445b919f021a03d4217921d0a4640aa271cf1d2266043407a842f0236392c117905d03564cb4822801d1db2011c03988bb257a46f44d284e32056148c8408281217a1afc2518e588a4701049b6929a89c722dc8cf811b1c960074805832b243a08ec85e869f0d962eac84044d9916e467c8b5811b1c96) (ReplayFast.packedGroup 6 0x257c47048c38db24e0a45dc9d512be13ba375c5930b1e170601f91fa8b3b1a1c39d4573829e1f9c1bd45198c4e4592162c62703ed0af620c839b088d0abe15782bd00b2015c6ea42bd855e381c02a8dd8855f0124025804d1e890aa602584950d9201e49198470850b06e494242739d6227c2116c4b7239d07be88c832d2351061635186a520fd046647a807a819700dc0a581d503de1822003d00b0196001c0b1839121360464364919a823304647b3811ba016032c0b183912136001c13c828b04e6411482e88b5221a266a08cc11b030a08b480580cb02c60e4484d8119000e033c3a38d9f1b46018c13988b7116a467c886823904760f8413c828b1d56411482e8e87201a096419182a906b615ca08dc11b1e3a06140b1869f0d3a420490590c684e709cc984411b800e046c145905c823709cc0c2822d2016058c08c80070236392c19581ab00f222dc8cf823b0d161b2c3c986f884e7402c06581630722426c00386cb02364dcc7254185830a001a135c06321fd058e241811902c6233c116c0070236392c00f8185850240aa0b1c00702c612bc84d80cb0236392c45a910d030a007c00e801b050a40ac78e8e8720ba09cc04b904513363d9c03180fb237506663648258830b22ec8c788b911e222d4914910d116e467c0038163097242c4257909b0892120c08c80cb2016046c7258d9f1b4609e4176828b0502411482e902b0d92266c80681b7223211c47b383570c7e14642cd859d00c602b475581fb1d0e3f7432f822d03c6077c2ef893512d616020b1c0070dee1bd4241900b0d96032c08d8e4b21020084176828b05024174815869f0ed61a1c0b188b722d6467c2279119047615c42e090c682c7046408d8e4b202e01e208cd1a5000f046c72581632056001c0258118800f058c8158007213642f480586d50196019c80c811b1c96061478e801d055e4af44d288bb231e12042cd839104fa09b482e9045202e1afc3748691210212b42ee8efb21610616003909b20161b5406580672032058c815811b1c9609ac743801b030a4af40cc4185a17a06148408691000e426c80586d50196019c80c81632056269437486bf0231061608d8e4b000e426c1358e87003606140b1902b007a42f480586d50196019c80c83911b4a368425690b100ee22d495e910d134a1bb43b9878121920bb413e826d0ed648ec82e90450e0a4eac94c8f672692484c318851284d7402c06580671d5508ae07e831e830b42f4003909b20161b5406580672032046c7258191030a4204010869100f222dc45d92bd22d6463c4d292dd218e058c8158349217a402c36a80cb00ce406437486ed0d7e1dcc82282f504de4b0482e41858236392c80580cb00ce1b5480c819100f622ec8c78391095a42c4240859b0309001e85e811b1c961af424b80070032008400e801b21023c74743822b217a046c7258497134a4af4485807a8457058c81586b3217a4eb48638349058e0932104d3bb12090796032826a800f058c8158007023309b48224007a17a046c725849702c640ac15788b5000e44344cd8118800f42f435e811b1c96125c0b1902b055e22d491484710b363d9c8868915208a3a2445b88c3234e22e447892bd134a242c003811984fa4172056c06326f2063a003c2d1221a411480683570196018c08d8e4b217a125c35e81632056033c8058da51b424eb48638eab03ca1ac4743876d14f6063c0fd820904163f7442d8861000e3c7401e8349049a0af4162935a800f10340ef822b045a0e1408c86eb000e150c88080ac94f7032c03180151cd924560b193369217058c910902a855f046c7258199a44201e20b1d0bd0196033c80587470236392c6cf8da3003e058c84d804d092e0abc03290450aee066403c45778d26007c45b88b5233e44348ee823b1d120f8414a87948333032c03181991ecd0abe08d8e4b217a058c84d84970d7a013406585771d0e242c82282af11e623ec8869229257a4034238807b0b3606440aa8e5d1ecd242e08d8e4b092e09d482e92550d2644922bbc0cb1d56402a0b1c0cb2016019c0b18576919f046c8fb8e4a82c7402c36a80cb00ce406408d8e4b003e058c47d92bd00f6405c82e8275208a2286025807682c7402c06586d500ce406408d8e4b055e411413a905d02c622ec92a41e5a0161e640f290b082c709d482e80cb2016019c135835705da1b54240859b0236392c3f880e925563d9c0fd8049033e058a157d0bd0236392c00f91dd05520abc349823b2016032c06787471b3e368c025879525fa24123cac6bf00963a2412d8311081a15ca2bbceab1d0d15ce466891505b9148e364801f009601dc45b88b522d6467c8869229089a113c11c823b201a096423884cd0aba15dc1f08311081a0a5431f8f7c8867193442d439180ce4b82189c021036e01d603a92dc846300749cd92371cdd061677d85dc8197046c7258313210200842918ed9008e01dc06588cf265a4114086828b2179043695e89a501eb1afc37440cb8a46046c7258ed9008e0c4c840802100ee22d488688b7233e4cb4822900b019603d41ab825b04aa19d435f843281eb04341c88231030a43f40c280f501f6148c08d8e4b1db2011c1899081004201dc45a910d265a411480586550ca6062c035909b0d92148412c90b108630b448eb423181ea0e4407d814f20ba))) (q (ReplayFast.packedGroup 6 0x22dc8b580ad011232fc29b86070bea029428981d903b61b848a08d5f2376468403384c6815b046c644801b011231ac0e68d21015a362425486931b4e34dc02592f70aee01da6d3c089197e03b617280ec815b02b40c2c2791a6d02b669081851abe02b4450c11b0f27129c64440ad82363224025801b011232fc03b88b5221a48a455181d7095e35c4364900d1d2e11c412c835719d6166c16880ac830b046c644801b093a13844a78279117e228469b411b8112519c65f408983b2076c08d8c890a4a14846cb8d710daa018423e8089002d046e3c98da71a96046c00d81d903aa06141368279263634846c488b70d2645ac8cf823b09c2446490e83211abe366c669803f0b1a052a6d3c275023523262908d708f2714946cb411b8a4a365c0c2931b247a046a0c2c491095212746b88d891abe058e3c99300823702440238d370a4a365c0b18ceb00364c6c45b88b522d6467c0ab85211ae2046c9588d89113a03c41458cd31a9606141408d20830b14dc30385f5014a144c27091191abe061401f900282370b4400d835706ba0d946a5811b0516362413e8d2125021dcc3c092ef1b4d058e69b81630a6e17f42fa81d701b6341c335865f146d058e02385251b2e14846b8806b23c61b5423e816309061b1c804931a82af2324886825501ba055c44c528189521afc940546b8c920812a34c68d0dcd03b60ed81d700ca03b2a33c05b22b1519655e9463958e21b454954618c3e0fac415545fa1ea10e2a2ec0db1415516e254869325ed24fe487893ea8b3437c5105457843228828b9d173023d51560d085a1055150fe3558035097650fa994c6ff26512a660ec81db006a005a524ca99142e02ac524545383560cac582517da2fa1cf2a28d10f04b1503e01e940ea89f166ca24544b8156290272cd2bd134a3962927c6ab28951e263c486d3249d513601f87e4a897140403e5449809a11c2a23c1d903aa00f40a254458692052aa21c6ab287d510635d86e8a87f1404233543d809a50ee0db8078a87307640ed8016a86f1a0c3a148a7914e19eaa1ac59f055150ce3ba86e491eb23d4039411982323fbaa18d1a31fdd50be27384a308994dbe365936ea67701240c9933aa85b102421c542b9476085c510498f8c560fe44c75429815607a2a13c1390746071a395c5d115451c86390872b0d11509629d860f015607a4467940ca8471aac354858ea8432084a0fc7050c115076316809f012e18241df81f6a837184c6ec5419a2ae00dc9e85417844e08a44f5541582f205fc00b54138a9a1cb4317856508a64fec2c790d3240950462b28590a81f0d249f5540d8c1e4c82a05c7290e3e1a22a04c7cf0faa1a22a03c4230ca6060410854058d0a19f43f05403884605b410654018ca605bc1074971915a25c29ffc65302de08429fec0b7002d45a68b48662a7f71bbc23984c0a7f302f40fc53f78bfe17e42de53f5942a086c517407d8f1601f2499c81510e224ca9f9c70109a94fc61ff8838a6eb105c9ba53558c664d529e8c63327a14fbe0988350a7db0f6c9ae53eb8d6209329eac63327a94fa60999020a73f0fdc9cf53e78aba24d29f2c25d06f94f8e43f93e18ec24f62499c93310554eae40193aaa7bf04cc2c853dd82e607229edc7190a7a4c229ecc42910b94f5e313911ea7ab04c49e853d38c4a193443d866ea7a30ffc21e53cf87fe455c2828d1aa79b438c42253cb84ea0bda9e4c41f11064eea9c8c62527214f1e2b68106a7870fcc44482bca7830fcc8b653bf90c6271a9bcc649082e1fac9bc53bb87da0e8422353b9852a1c6405582b8a7671d349d453ab82ea0dea9d4c4170c92211a9d3c64d0cd94e8e20f887d088d4e7e09881f0a73b151c7b3539981b623c616e88f10a654d6e1f3891b0f9223944ec935a953b1aa454e873ea72322248b6538b8c3620aa07fc0ff27131eec2b7538187da111a9bfc1fd1ed14de60ad884926eb43bc103492f910624ba9b9c2dd11de24629b6c62112d54d9e35886ad10794d7614a82b8a6b71c6c30d882ca6ab0ffc8b65337a1da431a4c8c61b13214cb61ff81f4a6431334277530990d64c22985c64b0cdd4c26205874b0c8a3d9a97ec64d10bd4b5e1339286930322944c052c188162112863c645218d4abe1f287c9105143261fe90c8a47711b42dc52338c8e105c8635221847e0d2a8fbc74d108d473e3558468926724cc4eb51b384c60dda8d3c437234b22cc415519b8e963d9a8cac625107113a626684e8935b26b43c151518c4e45428a9c64d10f619b28a8c8e3087a00dc05a8123002d37561f28dd51051432631290c8a2671abc23351258c4e10f2880c6d3029943fe2b48106a193221480250c78e96211a85ec64701b6081a858c3a500fe072284dc3ef10fa42068ab8633059a45b282ec23f069941162b285baa057133429950259e7e144a80cc139069d405e3a68f66a0271a042ce500b8aaa19c2802c72f22d93f761a187449ecf454c4234f45a21614ca78ec64f22293bee20b88451db343bc1024eb18db211e2755c645099a259a743d16d0e1a13ba737c7b70fc1392e3ab88469c0f1fac62b4dd9821e079a6ead1510669259e42389670a65369609f843c927324e44f24da3926627926cfc6271e8129ee3f5884492d7192c336491b87c218540558915822e07aa485c6210cd923c648d8968919f) (q (ReplayFast.packedGroup 6 0x45ce1fc81390fae0d3a8acc25d250d29ee3208a7aa2a3192487990ed04060d84422500987f645427fac88112f53a3e0a889769d13225c0664da787ee07d2048c091004645ca6d0c64302a6080a6cdc6550856216a6cbc4cd0c2a17aa6c4c16d08460dda6c0c61f03d135c639c8d1a9abf191c42d885708061d1c7a282049a9710ac8c545078766101428384349a6f101414a8435076a141e1ac82d889f313e428386088fe3008434889d10d7a1a4494e8021133e26748b59229089e1724a2441e58fe20792690c01f0d26274207ec0fd26b1341e0258e8899d745ac8cf8e8e953f00fc54f4cd3897a4c9a65fc02d0d3e113a650c15302aa2e02644c6d50ecd31ae35492de959f085c10f8a1c94930c843a2494f801611f24a3d1d304b125161ae9188919300b434f8238918b12e4a21489d8f1a06ac95f88fa9137089c1108aca8feb086c567478d8d3e3fd2303c60713e604445084607822e044c4f545238d221132169c4ad05a50f3e437917710550b4e28091a083c7111444741858f1a06120f0c4c51545073644a8838830b1b5c17387e882c705d40e241578102021c00b40eba44a27aa057c1d703aa492a044c6d30ed5017e02f80891b02055c64484b51ae212fc6c480af1abe03ac690869f09064e3c02f80891b02055c64484b51ae212fc6c480af1abe03ac690869f005a120c0ec81d5089e4b3c2b88cd30062052c1908efc82af017c0388157015e13146b88d5f01d6348434f848318d60734291818482af02bc6af80eb1a4200b402f848302ae058c03c81b31a0d058e0b18cd301d634840448d8100be12cc6c480af1abe1a7c016848307a6181c0ec81d50bfa180c45b92bd22d6467c4d2844f089a08ec8ee94410ae20c846d0814b0196002c65080ab22b232fc0ea81d723c6341c67581fd166d058e0448d8100be12cc6c480af1abe120c1188157808a011c1e740eb815e357c02f8483011236040758033007a322466981571ae212cc6c481ad128a4e944a7415781d6017c019846d015e0a0426240eb9b4e02bc02f81d90bea180c0ed80eb1912055c2c78163288e020400b41638112360402f80eb191202bc6af84b51ae21af4348848303b2076c669802b259e251c91489fb19d6017400b415780be02246c080eb191212d46b886bd015e357c0ab88d919a5055e0ec81d50692022c0a140eb815e357c348805f090607640ea81db004203ac6b88017008a01ac1188ceb19a6068403c88b722d6113c98a8571288a366a075c0af00e21b8402f846d098902be0448d81149202246c0805f097632240758cd3035a02bc69081db03b246ec00d84ad1ae2013425c8d890d7a120c0eb8079116a4434914944913f6166c67580691a6e40341ab827d03960622075c0af1a4201040448d8100be12ec644801b095a35c402684b91b12120c0ec81d501d601e495e89a5136e366c07bc58d288903ae02080891b02017c25d8c8903b207540c881b702860d046a540af8112360402f84bb1912006c0578cd3007e02246c0805f0976322400d80af19a612e46c48693095a35c424181d501ee366c4db899f260a27448cf8ceb032203ac11d40f7815e334c0448d8100be12ec64484b91b121a4c2568d7103b207542c6814503222742057c0891b02017c25d8c890972362434984ad1ae206b44e8405f815e2a8c02f8cbf00ce016c464405f954602bc02f8ceb00ba01ac464405f918a357c057800b0112360402f80f71912007c00d8d2119421acc3fa40f7815e01846b8805f029e23146af80891b0217f43018163194201fc0128d210506352c2dd889a80bf017c69b88c51abe02bc02280891b0231ac0e683bd03aa17f42fa81d702c632840488d0703fa282c0f081df03c6334c905883d147a48e403f8c89201222dc45a889d02ae03dc16a82d305ae24dc6cb89d90f3220ac2ac88610cd948e60eb819d13d940260578045034201ca524c1631941017e55180af00da017c464cd71092a3222462caa3118a128464448c5815e01842438d7081db1ea42aa40af81da36240578d5f1173127c55140af83b2076c0578016879f456465f40af919232840ed81d9237634840128035007e322466983cf09ae456465f8091008e341c0d281df00e602bc46288b8879f00d464483cf11920ef40ed81d923760b3c65080ed1b1207542558a48919303b46c480891b02058c6af9439005e32243c9c4a31545138e887823882c700ec281925681db02246c0828d191246646b880e3892a2a8a056c48b154502260718cbf119203b40448ca1007602b40309438815b022465080ed0076038c65f80ad1a4231ac0e68c89003e011c91c90091a6e1e4c03b901109c6365c0b18d88a473038c4648cbea01307640ed806d002d400e2578158914300bc06240ed8a6e17d4303850d1abe038c65f80ad1a42022465080ed24ae0a9c0178c89093a011c34f802d023748e411c40e3815a34840448ca10a6e181c2fa81db03ae03b415388a100ce046c0718d5f0a1a0b4417682e5005a1a7c92b8d971a6e00bc3618c890096514411c48a183ae228474bc2ed01d122866b8851f1b2d046e0448ca1007607640ed8067002d03b630381d50bea076c06480c300761432056c089194200e40ea81db058e030a044c089197e228405680ed1a6d02b6056811b1b4f0a046c4411b8236322400d804b00ee) (ReplayFast.packedGroup 6 0x45eaac3c6290a2a17fc2cb558585da0332ac1d2b70119560614f80b724bd55fe35386a306a155f61438350aaf71a1c341880caaf31594abbc45322f555d6354873c90b34f6442c86510db62032090c121108d55ce328885e9db34ea420b86491db155c602d9252aadf1ab439e556d8fd62122ab5c5650c52114c2c7417d8d061cf20bbc17d02ee005a6c4c3151b110d8e208864923160d8c1015493903e524aa3bc03700720d42617d477185d46de31491b6aad310aca60553b8016039a630d53b25ed1c1e04e870698bf318462f55678c664d5488086ff0199559638688369a3718bc68d87232201558ea3e808ca99f18c41fb94ce98c331844338c2eaac315b4304555f87b610ea93cc7d724f115ce324841721e643b42b9555d86961ac41a7555b87d20ae4951882ca8870c54a215541852a5502a4dd49b07a955660188144aaaf18bc396883c9303531c15c42518816219c21d424f84a2093c4c05555852a0ad2aa9c03b252d55463298214aa9f107c44093baaa9b22cc4ba44df89be481aaa5c4150e9a0b72aa4c6290a19551e32981810429551636c8808aa87200c8da55418e9e4dcaa9fc8af13c954f699883d4aa431b2ca90553b86864f42a9cd12f087154d630c953492cf19144b355378c320f74a9ac11103cd54ce0b892d6a203366c88080ccaa631074223552f8dae1da2a71c7e7029e538aa96c5f9016a028aa95c3eb135d538620b864929c24ea299bc411266d54a618a8376a8fb0174a3e5515814a5452a93c21100c643f2a92c3f5027602ec0f85523939a43b453d55218d9a217aa8fc02f011950963169424aa3b277c53d551b8d9a2022a8cc643082e29ec0ad94e09243248446d55178212071aa8ac8af1b01544e02e818aaa23107c22354bd8caa52f2a50c4292941543ea2389d8aa1b05441b354738c5a51caa85c6492411542630d84e51055541e2028389087151dea3b8c5eaa0b490c3e55503862e03ec1a5550187be20a2a7fc80310bd53f69388d0ea9f722547d354f990d63172a7bc3ad086953d60b781c4a9e704e41a8541d87ea50741a554f1872e058aa77c76523c153b62ac8e9ea9431d943b194a0a9d71f5ca3c54e987860b3a6c4c25d1b11539e3968d1a9c97191472554e580b6018c0e14121a8ce279a08ec17308ea16fa001c12100060472a71d18b29c343bc1014573a31615cc10154df8bde17fc28a54dd82720c5ca6954db8ec20332a6ac40b29a953666868d0f2241535e8a18d80a9ab27344ec915128cd057e0b5815ea93f0304a4f4eff8856033c77f54d382ca43faa68c56517e143a60ec831721d1532e30f83eb2996079aa53c0e1294d533e09d93f8a99b08cc1a554cba28625d2a64d3ed298f243c470437586ea0a42a62d4c1273d530e93a800b24e5530687e8097291552fe32a9114a97b0f5487e94bb813a522aa5cc7db069d52de094813b002d52d6897843aa96743d421d54b188a6144293cc3f724f152be87a8204a95b1344a45534d8cfa4d329b8c03726e152ae8868256a9530f241dd834ca94f037c00b512d842244b40c554a586321f02a51c317002d528687483190d1150a631484532852163a9b9c9a708264dcaa4fc63103f1143e04f80970a1d527609c9478a8df2004a37549b899e13441525499887a07dc01b80c6a92f07dc21e803724e5525689783a8a9270c641ea54918d0219f4406548fa83a0d4aa46d45f2411522e10890fd00c6039aa44d0f50869521e01d846aa90b00540c554838c623f3c28281f6a21f443c11d54818f761a22a3fc5571f9d51f602d8d4aa8f7114c286547988a61652a3bc87118b951d632a842b10bd51ce09f81f8a8e31d94344546f8ff61a22912c62d244951b614e91c0a8d310148985467916210e2a28c7632381511e458843aa887108c1ea543d921e4fb2a1dc29d0e1536961fb8da4a873056c3218202a85317fc286542587ea04fc06081f8a7171c549c5541d87920b3a19dc33b059d506e09883f703f11d7e1fb843c8eb71d6c3af8688a02f105480b53578d5e4d5a46ac81711a94bbe96792eea5bf21a496f519b90d2466a3f8c4890fe1503635f9468a7e30754a0e53c587ce50929d5c04b28754e9624a943c8463127c1184efd8d3e3bf227dc49f09f5471e24f91c6a47f012c91f5289807e4a228fbc41523ed4e8e3479440a0071a948015391884a4eaa976c56527bd420629d940ca0bb0894a0d4efb8c923bea6ecc3fd2101260e1f18dd88a2f0fd482e44e18956145a012c02509c1074e01d92ec81f3074c07c48199032260a3d9c8190f654d961f39280a31719248c54a7b882229ea6c0c3eb1b01481e0169206833301640cc52af8c2e4aba9a7c3f327454c562509314805700ac9b252c58daa4d3a142c05d050936963168da4a2a718948a9405780ae4b129c7c41d23e524264848826a64f0fc40fa40fd867a03f254fc6af153d4c161f99390a5ef18cc9f84f3b897a3cea23fc06d08fd4a6e020929aa5df19540668d9b222a1b4c40652bf882e43cc87692bea5bf48cc8f290dca59f10749ff52bf8c92462c10187e7029e16f2958c60f0a8e198a940c61d2851495e30e93c52851492e327866ca47b187421c912f2851466e31d8543233548e60fb9419018d489621e81f7012e46028e9c13d03f146ee4ec88b12391462e20b8844a2ef185c08883eb03cd))))) (q (q (q (ReplayFast.packedGroup 6 0x5aae1f381e897730f9c5dc56a9aa7207a218bc125062d5a163529684ad4f18ec31e8a3ead4b450c4c856a388123682915c40924555a864c88a46ad3f263433140c38022002c06148e791ce198ab4ec6dd0d115a6e59994878bae310a9bec50b290d2a6e9be8a9a85470a8c385564fac9e1192b4cc63b24015a5e1ee9200ad2b0fe441e5643ac862792b49c3c1076e0d328fed1fd07515a4600a800f018d5a3e18c8ff6ad1b18cc41e568b881623525dcc3eb177151ce1fb9472959f195c567527da4fa2a8a289d2970a25510e0eb9442a47b0f9c91e56898e5e562254dca9b13f15a1ea5b843cad0b00ec234568387ba07a2128c3df04a14df62eb937ca8ef51dc93943178ada0c5a552c60f0c1a2a92b40c1752a5159fe8d0846323e21abc1a852398c66455c04b9238acfb1a8c353834cacf71a942344c298c22183461456798fd630b2611c3dd07b62cea586d679161a173461156798ba617145874b538c26183c3068b52ac9f0104b274acf959e27b41128a0a959f2b3c10d89eaacef2e442e28b92aceb28fc10f8a08a4af0f9c92b4c5b98b6171462a567387f2502441e450d8c5e1432b38c5910b261f64233566f874604e486a527d8bae2812781c5cb24f90c5e18b8f02a86f19f4a1b566d844e2cdab35c6110c26183c5ab555d87823fda61cd55d0b9a175c61c5669995a281250bca89044e285ab33d4750856252410856658ad61fe42de4b5d8c22184c3068b5cacc730845db936516992cd61ee83df16d12b7e46e93649137109442f47f591361fd444d8adf044a2cd244dc22911351fd610f87f4acc31aac23154878d56521a1a9c3c1076e0d4ab2fc4250ff65752b2ec13500852eee2738bbaacb70f741ed83df1679239e4738202a95f1024a575659a8de217a42ac81d062a2152b2bc6932cab01544a2565383720842a0bd417142a08944fb56518d5e1f6ab27c3f5007600fca47562bac562c94b26c5c5164158beb178c2cac9705bc2dd53f5a7ea089c1108a0aac9318443078c4aac8f0fdc0ea9645a9460f52b21c9610cc5590645983a88e571cac559563f8cae395ab1ec6850cfa1f6ab1dc06300b6071aa87c3df2a1e5402b1ccae70ba62e42b1bc63d081258d633188e7040958ce58985d3184d58c6a2f8204988f1844307860d188d58be2e28c26ac5b58b410f8229145d58b64f6822113ed557659285cb162952e61a787b52aba52e2b15c5cd0ba6313a54dc5d3153558a62e68c2ca90b0044a4256278026002c0a552818c86056c103512fa6ca44bcaaf4b6381561c649404b2b96c6085c59556258c56481441c5623a3ee44fc9c55621a27e20aab0fc3112be158760b8826706f90536319814caa1b103ca865381883e4e02b0dc6b10fb958663da96178fba19f48ce52ed8c5a4bb244ec0211139585631681f6ac27018c0c356118d5a0932b07c10107a9559e1ff956686e702ec09781f082030dcc080560d9b360fc4a98842b0caa08441b88feb019a075440e810107aa0c14179553b801a54eab05c1bd04210396006800b01c95826328885ca903520430455f7898a15629ecc65127b10406080926e8c330f8c30c4915a7a2048cafb94028c33186448a56078d521f8a0f9c631025e07ca933c16724cd58164a18a7aac070f7c1c292af116648b2b00c15b22f94e061cf9380abff05cc02d81c8a93f0feca4f51d38c5a0fec05d91d2aadb1044ab655fd8ca64b4aafdc0a522ad57e618888de866b0f6419a41f3817a07caafbd419294d57d6166830cabe70f7c415522f8db248baa56c5f92959543647589252a1957c614a83e11199543618883872a1920b61f2882cabdf01fc14855ed870e0cd2af5c00d002a0522af4d3d128320522a71c0bb03f14566210825d082e19248ac94e306f1579e20c8399088d35c61fe8d70a92b0e2ca4a8982abcb0e14a4455e387fa0f52aeec6290a2a577428948df87c6237cad455e191fe1ce442587ff28da4812880d10122d9577e00a801301cd57762298558abb70e1c1b351018e4a44023dcc7b90fb9576640192d2abaf1efc2b6831eabab0c741bc412188160482ae9d5c3108d57462ac8fceab9f4ffc40555cd87ba439aae5c015001e0312ae4c7c90c2e044c6ea556d8c8255b2ae3d5a922864abaae1c3eb2b8557161c595391305570e4ef89e72b8356aca3348df822e237aadfc67d0ed156f60aa917cab771afc12d49af939a236c1f189af064e25d2ad9d0f321da51ac9d480cf2b6556e604581c6ab6f0ab449655b5892a1b244ee55b38e8e0bdaad8c7b5101153fe21294feaa8f1b3c344535d8846551a940d35d298e4a02ad7c7b5280a2022ad6c25d227556ae1f595aaa4cf0c6c8ac470785da0c321d9c5690ace0c7a179c2f30e0d0ad61d98323056945f620887eb24ce29ea16fc6a922f90b6e16f83b105b552c62a694b0ab57237487b89af065e25d2ad4c3e30c32045c0f355a7880a10e2a1cc40f2871569633e87dcab47059418f55a18822431aacfc8dd03cd567635187dcab37016c07348df91be0cd2accc0fd07a931861fc8c61088d565e43c94daab2b4c749b255938816431a15bc3db056d51c63b194708daf1b5c3b3559187b60ae26c4c3a31b11563e0058144ab1b004400580c6ab17192420b8202ab130fe43eb862b1079454620b9150a8d7105ca355585ab0a3faa0a0c45d0282) (q (ReplayFast.packedGroup 6 0x17cc359922f1a8a26d44ce89a5221a48a495e900d08e2055403d49b58bf617cc410860507a61acc9178d4504fe31e41408d49103e206c4db8d51136a08fcb0d49b58bf617cc410860507a61acc9178d45281e332400e94549357128c24b8d431a8a1b64b7c484184fe015c63c8d2d0096338c1408d492596241488692bd133a210425593a31aa2503c664801d24a1235e40f881b09464e8cb0d8d5090830a0402b8d491a5a338c965910d133a1afc13f8c79060e0b246a68841092e351463994331a9d21063468d2d19c64b2c886899d0fce1afcb8686e718e61fbe3ba8d4e8cef006c346942e8413139c2264057850209fc10489ab00ae34d4674804b0d8e4c4c0cf8905257a1fbc6ae802100f2120c24589c10642210433b93eb049a363c33e938713692106005803d19a2235c9c247ef850234d49898905257a067c33b929b0642270233bc2811a6a012c16387ef193d015e10483cd078e0ddc02b867719e621046708d3906c21dd460b48418cee33cc35d89ab00964c4c482910d257a2674a198ced033e2704190884126723582420ccf325360b1c65187ef803601ca33bc6bb13561dcc1838c890dda1b9425484a3092e19dc346970106be4c4c48189850fde2104b888d590f5635a2b88d29b06425c3e0db89c0ae0334cc6978d3105a634e2644c99d1346269488691bd257a4c4c670804906c2067c1c6933906424a6c6974057841226ac1e683c706ee3224185805719c234ec1b087972e1e350202bc057259b012c25590d69913015c67992cd0d1a33b46448d38a59b1aec372899d221a4b3498997111a754b36966804b11794b366708361182d015e35d877319e64b3469c8ce11a761a34b8886e9133a48a402b9700ae23125cb80cc731a614b363b98cf30d76012c923910d133a32246778ced25d6125c6398ce699e7208440d92cc9913012cb80924698e7208440e8c8893570a0413f8c8718ee31cc67997112dfe323436a8c81092626aab88d2cb221a2674481898506be1afc372867715b95bfe410881b0ee61dd464592cd859255ba679d2cb221a267435f827f1042207c40e96f918fa1a4437287730d121ab464587750ece3232104c281079a0f1c1bb827f103e20741048cf32a8a3242679c8210c0a0f4c2fd85f319e634d46708d3f0092067c36c922f2df21ac46978d3d2dfe4ce2679d2cd0db2364467985092e03067c48292bd095601ea99cc4a326714b360258821103e2074b7c86890d161ac496697012e265c444085713928a33cab88c81f0bf6207430088090b795c069668ce91aba363c0cf802100e95bfe45b916b26294b3625582af89423572104c281079a0f1c1bb827f04125be4b8582ae8dbf125c2518d56855f0abc40f881d0dbe202464846dfadfe4b3436f56ff903e20744048cf2a59b0d740cf92cd133614246b752cd903e2074481890525564af496680790b3600844088d668dbf207c40e96fe841309fc1578281079a0f1c1bb881d0d6e082469a8c7719c234c469f84970dbe22d4914933d08e11b7e0cf849700f5082613f82810dbe1b4c6c88c9119e635e424b8509033e082236fc281079a0f1c1bb86df0bf618042dd9700a8671a34a1953cd90ce4f32b87c81b103a301c60d886718395c366968ce31a8a26ac6a9570bae1631f424a8d56ae17121c2508c80aa37207c40e951aae1316ec405570789263512b82c49f094a3562a2bc1f7146d340e2528d02972b515c5494a37a7ea28dc547821914392cae5958b94ae07305c1c48c3099ff124c67f5701903a202ab7fc8091a7d5bf636c85b7102149c63359270adf719f440356f99042207c3598688adef3534a1f8d46891735bc6ae848b190d5bd6983854b26915b2e1f996caade71abcb6456f190da4b021e7c5470e2a0f3ab77d6ef15821c6c55456ef8e321c5c55656ed8d22122494e56eb87e207c23e5c5790d361f2a4a3c6bf128d5ba63a688d4adcf102431e9200aa83036caa056e587d21c5c1e754a1903a5282b71c63d0c2221bcb1a56db884259624dcc93d1367237487b912312e924a6327841d042108f634f823c924f0d741c68927125244344d949299252249c4dc910d2db55b862d98eb08cf319e43e55217a42e4032b6fc35720195b7602d808ca48b1b2492256db8f9619e47f95243a48608eab6cc32d20e15b5e86c822729694f362058641279a0942b21d6432581479631e88690cc647948c556d58bfe17c42c756d38c964112b68c1b51be15b3e314858e847b08f42285059800a42dc1969058ab1f004cac75163805a44648b18450ad9b0fcc41b490987b21c5c48456cb911220e2b64c62121f5523e1fa823f291d5b1ea95931d040556f618895bca0330c541cb9018ad8b109c32a8feb2d8708440b294a6ad830f7c38b91a52abd5afe3098a20ad7b1cb443c8834ad770fcc44394e6ad730e1421b56b78d9e11e28e0c72323815ad639987d310795ace06d8f44ad6321f44955269902e0a5493491f6ad5f0f8c0f354eb827253aa9efc62d27bd53e643694f8a74b007c9d24bb987ba2ee2b51c21d2d454a062079280a4cf0e74933553187e254c2a69c12729a5514615094509c97105472556ad8c42492a82ec3e320b94b1603592c49a6f007c0024919923234da4a8c05912a139760318e5c92670f7c49943cf8c220f3ab54c3dd2d512f1657a85cd1789) (ReplayFast.packedGroup 6 0x6c6b7849500ed0b1e6c68d6f00720b1c12685270a5632f2293c2c700720efc2f98063012e5a1c94b450b8b3606dc154852b0032008400d801d197a357464f8cd100c60b1c9449296889b00ac1408d3508620f1c1e6837918e6364212bc64926e90916908924481f300ac13f8281190d0106410881f2a8d00ae218805704fe0f1c1e68041048a31dc63e86bf0d2200ac64080f90002014463791e306f232441af825701ea1b9424196ff0722323212bc27f19221a4435f881f1036267c4ce916b221a26f412b82d1089a166c3f987af093e2364647844f18e21ac44da444d80d61a4413f83bf0be6120436a8c8d2dfe4e5c93b81f701ce120c3a8800d002a521422781cb0ae251121acc039058e49ca07cc27f0056320435f881f103a32c44ce910d248e096c64883572df900ae13f96ed0d22122402c88bd19221afc634814f102620744cf899d134a45ac886922904b2096c23882d106ae0d642cd863f0ee2323429585270ea631bc4cb806324ee39b42b18c6d011e009c452844f089a18546cb897f01f200ac40c4245808210c412287f1092e1af4285865d0dd9142e24b89a5257a33ec0d8807a848b01042188057048a34bc025850b262644344ce84ab0d7e435c32ed2eb0ee633cc6b0450b9aae207c40e8d670a1616dc36c89490d1620442418ef8848b015c21882450cba128c34886b3257a269407a86768d67008402b8431048a19744208677903e207469887ef1a7d197625186910d761ba44cf899d22d6443498993151a79091625186910042208440f881b0d62197435d86e9133e26744d2916b221a4af4971844d262615c426b87e3048a08fc1a48743198e34e40d5867700f2326402392731969197635884a30d222084302881f07a617ec2f9881b0d661a2491786b70dd2267c4d2916b257a4b8c32e89b58ae20d243f146b389461a4440f881b1a6203d44cf916b25c615c43ed465d9a7e336c02581ab2671142e410860507a617ec2f98d67245e355a020c4310cba26d43598041092e2f5c285801b18321a343478d9d17aa4eaa60cc01b036e2742359c0410b1a1aca285c431136a142c0db8c188a175be440d868d0d1e32946ce82c70a1650da60cc4310cba26d40208bd7092e4ef407a4bd7adf22f5c00d8c99058e4a6ca078d3d136e26749148fff1a7e1b4c69d852b0a3e32d4699850328ed2f5e0db8bd713a20b24347940f1a79010624b804d0082331c00e939b17ae2f5695e8cf3134a4cba020c1b7092e0134b7c86b7103a01045ea89d100f2277434692bd05a2269437687730e9e1db460c4bd5892e0074667934519b61b4c28f8cd6808306dc24b96f90d6e010460e801d17aa0b1c281934524e6336c65486d30a56335a60ec497009a20744e8807913ba1a3495e89a50dda1d3c168877323ae30666798d988d671acc40f881b0fb52f5e69c81b70d1a27425eac01b003a325a4dac65d04fe10c463b805904fe5be435b881d09264d1464886d3191a5bfc376899d221a48a4806847106ae4cf207bc04101ed1976b7c86b70d6609fc21888210c0a0f4c2fd83c70be620741e6865d18ee320491786d506f23244646835f2dfe26d43a88bd519e630646459433133a44343ab825697ab5be435b827f060e1e8494d940f19160c846389433035e4d4c4d1475199222074647868f0f5e305c60e86e50602267c5e88751132d26d6b7c86d5191a17ec35985f3104218141e9922f192220749918c948cbb5be4218881b136a2f5432e8d311ae6012c1648cf3286e1e8c2858d6b193a12a475e465d97aa10c44da86b3104218141e985fb078e17cc40d881d079a48bc1bc8bd719e60b4c18587a10cd232246398db31b0a197462f4c89903a51946a04c7386be2a0a5ebcd39259a001a5eac4312df21adc25581b7277a4baa4dad6f90ee633cc4da8d311ae6012c34687751aea1b4c5ea8d78936b5be435988210c0a0f4c2fd85f3245e1b544da8dad0eea001a4dad6f90daa26d46cc8d3b0d1a012c5eac4ab117926d635984490eea1decb808d832626480c4828ca3257a006c420c4ab275510c613f8c791082350cb7c84311a8a1b3c36a8d491a9e26d4b7c86cf1a922f544d292bd095601ec0d98cf897ab5be436a8d4f0d9e352435b86ed0952351c16994331a9910c621882811a9110c64208d432df21adc13f8c791a5a012c02b849708622f546a386ed133a269488692bd04b214841688cb700c649dc9958c9a97ab125c410881b17aa50346a682c90f4655ba5eac497009620744ce89a5221a48a495e825908e20b442cd91d71a9e14ac65b8e5d032201ea218c6b7103a1dcc6798d4d0eea1dfc6a78d4725d62674886843104b121064208d450502352413f87f118f126ae17f876c91af2f5c3a58bd49083208440f88411a921a9caa348419a5a015c13f8c791082354c36384a311ae1b546a789ab242a26d63b9877519e635324d5c4a30042012c97f48d78d221b1c13f8c790042012c410881f103a1a2435686b1048e35346a888d70f5e267c4ce899722d6443437e893104b2353c6a382d10f321da2420c81f103a1fbe2db86d9100d015e13f83c7079a0ddc140805718f234b46a48ce300961afc4208d53135626d46a187ef134a4af40d093388fdf207c40e92150ee633cc4ed87ef1a9926d613f8c79050235244d586bf0096208430283d30bf6))) (q (ReplayFast.packedGroup 6 0xb5c02882588f97208440f86a50d111e4e55187931b2a1b6444f8821103e01843448c950d4a12846b447938db21e4c9c18c948f27252467b8497005634ac00f8049034212ac03c88b5221a1b6c1218d4106ae56ea24bc7cb1b2a1e4ca228c951aaa00ac6959435092e35eca6b8527120e1aa41738301095636a46d787751879535e0158290892f1a4c00f84971a424a7460683871fe150d63e58d951aaa00ac6959445192a0efc1e68db1069a0cb42558bf68f9735540158d2b288a32541df83cd036e535c6d994351b620d3419687af17ee27043e584951a8235a46bd86a50a4d50d6a6b8db3288a32546aa81b7005634ac00f8821103e1a8c34480410da235eca1a8d40a9af546c3c9d445192a55bc6ca94d72a8e35ec293802b1a56355400f83572a8a07bc6d886af0f2635a2aa2d445192a55146aa556fa9ae551c6bd85271aaa00ac6959445192a007c35186a51b6235a488c88fb129a4c52aa3d4d72a8e09e46ca5547805634aca228c951aaa3484aa2c1b11a1d535e1ab8d55005634aca228c95078e0f346a0837906ee25246bd900d120a4af49d254459aaa00ac695944529ae09dc6a0828d1b2a1afcaa28493093e35ec6b492e1006a50fc6d7808d1b5250cc4cf899d233e443490e850919ba06e467b5545851a3654a6b8061092635eaa6bd4d72a8a0a346ca55459aaa00ac69586930d7e1ba44cf899d233e443490e850919ba33dca84c0312a0f0174a44c1b9011951166aa83c7079a51141468d95291236cc13b8d4106f20d7c6065489a912535e13b8d40a91300ac69586930d7e1ba44cf899d233e443490e850919ba33dc07d805d129206e44a88d7aa8ef1b4c28554459b0e0a342528d94994f12745514bbb9ad236a40158d2b07a218141df85f3194e0b3c28a82b3177550dea5a81e8a4870e2c92152b58aca163a588c41f2ae52c365868b109857003c95a4c25989a21b46104b11984a30ac2e48b10a44304c491050ef9c9643bc4d3542f87b25b9a7f6c3971fd9169e2d38934a36b108c0b6839723694fae4c7968911294ef644a8d70a7570f649d54d75a1e643b44bb8d752de14eae1c58438a747193442b4c8987ba32229cdc42510b94e1e32a9352a6e721a49b9532388324c8a9c2c39323994dd631d91f6a6e71054b7453619f263f8416b8ea4a6a721f44bd533d90ca2642997c3e72a694c8e1c991b4a643105c6d05269882a49a298cc1bd0b7d405e38c9016a62721b4b4552ffa9125a8a96ed62127514b36204955ea5970e0c8da46b3923e155a245c6b309154a268b4936496c70f9c5b152718e324f12928c40907ba10ea921d6a321ea50b2917c61307ba5b9a90ac8732a01484611096e695bf2b7c4c652038a76198a8ebc72d26a9456e1c98446a287269c26680db0a763d1245dc53d099a22ea857c557215d44c63d48558a1af0ff43978836a00b0ff48025019880e10d26eacdd513b20ebca334fff852a036c9b94f258a7a4c8277cc5571f8d3bb6443898e9d7b0ffc0fc4e5d88564ffa276d38b0e2a27544af84ec9b5b194cb254d8587be541a6c1c315072610641bb4d798f3203326bac14f0fce16fa6b9c71b278935ae20f93ba9acf18ecb784d598c9616e26abc64b0b75354e20e93609aa3193c6a6c6270cd934ce312930a99f7109c9ff4cf98bda10f2679c6c31fe532d624a84ab09424182654c6510c11329624384931c3d08f6016823c9947127c71548e78c7a103c4734c7198e254aa64ed6a526c932661cb9680991b109c1084c89881610e263ec3eb11ba43dca848d8098e3450ca304c6f8f860424a654c69814a2b56a6b94608007077c0d3800293d3087c10d8ad48937450424d89e8987f19f4341873e8f971a7401692430f9501de02384a900ed30660248c188237013400f811a983b1a4c3734c19803e067c03c4bd78fae40625eac3e90e2e18444154b2b9e3a573a34bc0352221009e34b8026951f2a3c79285a31f812a3e2d0859f1e61287650e8eed0af23bd250ec57d0af63ec2500c5912266164a39dc6ff2b7e1cea4dac02d089d265e31296ca92ff168467b49478bf618042dc8c77192232041af859f1811231e23985b8917b0fac8989460914b12c494548418bf617cc93848198d961b343688dad1a9e5c3c69d48138daa1a220f1c81b103a1eac0f148118096251a104d2dd22b6486a013c02704111fbe366850a8ee3068c0ae46d78f321b5a3b3c04d003a06ac03c46db903e20741b7c6db06de20223a9c02100ed1b5e410881d0dad1d46410881f0d111d0e3a78757187d1c7664384951add1b7e46988c68d671b7c640848918f91ac65678b2a8d5b505c5008a8f0446287233dc4a5091a35ba33bc6fd0eea1c7232ec35f035e0e322b1c821103a1b543cc87668a5701240cf93388a4f208440f969c805709b4015444d903e2074218c6db100d00ae13e802a858f00f498c4243903e2074aa240f98d22128c971405780ce039a015c28101f200ac21880571042207c40e82c7089a1a2434586ad0d62090c6c58d8f0a4e16dc40345279a6a0f1c40d83cd06f23644363835f26261ebc4298c1b175e1c4433d444d850200ac16396f91a6a09fc6b7848b089a142e40f881d100e20242cd835704890b1e07c802b050234d4025843100ae207435b867d089a1b643698d6f1b1a142c405835704b6241495e82c7193e) (q (ReplayFast.packedGroup 6 0x12944478c0318022ffc17f8305087a2f3c5d48b450e9a271a157c1e3008208b41898aa300c217ec1e384910a6e158c108849f055e34b46a78d4319c65bdc35f80552866267c4ce919f221a3fbc12c8c9b05a20b5c93a8cb6855f0f3401583bf069a0abc69e8d3b1a5e0cb4a1f838d1a710abe01583cd077e0d341578cf119de3394196943f19da0e363ba8a70855f1afc0d1835d1fe6240c88691bd133a0e34157832d287e36aca198d9c892317ec2f9881b103a19ac446431383c6010455180498bf618042dd83c7079a0ddc01583bf069a5c1c67f8049092606d46bb8d3119ce249c1ae85c717d101262498312808301241468040862735dc1968d448083012411681e3008231e43d3802b103e0efc1e3881b079a09e41898c8f2b3a444c1a586cd0d9e482c1bc970b128d0c4e63b802b18ea31e4410881f077e0f1c1e687c3065a0d341898c910d9a149c5fb86890d4a5c2a189c7e706be0de45f6427b89222a8a0fec32d14e5010602481e304f200ac0fe831304f6010469343138056128424a8d15092e3462020c02b1a22012c68986050bf617cc30083131a2a1a940208d17268a1fbc69441fd83fa2a8a293c3c7079a25241bb951a892f1a94020427b809208b43d381e3103e206c40e959d2226223c190881905fe09ea0fec04903c609e4015881f077e206c1e681fd2e16125c905834b2b39125e00f84951aee35146989119036e012c47a41fd809208b40f182790f4e00ac41083bf103620741e686cf22260d344479301092e0bfc0fe8355094235946b18d2f19720cb416b8a548a1706dcada42af9a860cb46b241fd9a86128463c419b8056066c6898d27065e33120cdc9d3065a0ccc66440498056078c0cd82911546321c0fe871d055e149c6a48ce9033e01240158d1f003e1abc6c7848b91ea44620fec02b1a3e321c00f8d4903fa25242938d910d162a8c25084a71aba35fc35786ab0dae363c6c58d8d22321ebc36086fd114d07f60158d1f190e007c6a4881b1ade013438e81fd032201e445b916b233e44646c7848b1aba1a7c28592e2891700ac40f83bf10360f3490586af06961f720fec71d190e07f40158d1f1a920efc1e6848b24160d346c7832d036e2c12245c02b1a3e35241df83cd0696514c66841fd89162a8a012c025246e4caa0cdc1e303fa066c13b802b1a3e352469a9227001e00c401a8cd11aba0cac3c688f311f2443491491bd0af6544c32f865d1b21197e2cd89491ade121c922457b9a6a0f1c1e6835706f240344a48d6e833700ac68f81e31a920efc1e383cd19d2066c190834d0696482c6ae82770d3e00b41bb8d3500aa08ec479910d248e266c6c882431add066e67481fd0056347c0f18d4903360cb41958d8f19a2482c0188d5d04ee34d404680611ade121c4aa419b83fa078c13b8ce91a920f1c1e683771a6a0d74581819b1a0907f611681e303fa35fc0158d1f1a920efc2fd83c70be60f34682857b03720d2c668866b0656197c5fa867b1292364413b8d3506f20d7c5f5457b9a0a17ec551822d03c607f46bf802b1a3e35241df85f3079a15ec6ae866b038a197c905834d1b1e0cb4537457b893235fa0fec02b1a3e35241df83cd0f561e4c2b18d8d03fa15ec1a6834b241606e413b8d5d19d234d434f802d0d86443c7f941fd8ac636340308d050056347c6a488210bf60f1c40d83cd065a0cac6c78cd1241606e46ae827719d208441bb8d3506ba1b0c7f98901233e232415395751b163fbc64f87cb03fa494c65e47cb96fe1c5c5c1457b9a0a0efc2f9881d0c0221040dc8cd1087a1f2c6ae85910af62fe43a58bfc908335241e383cd19d209dc1bb8d3506ba299a3c9cd6f1a0a00ac68f8d49077e17cc1e686010f2606e41a58cd1087a0cac3e58d5d0b22121c2bd8bf28f9733440158d1f07a20efc01a943f0db6362c2818c9f059e077c1598b388f2735bc0158d1f1a920efc2fd83c7079a180467485bb038a2a8c2d0848704ee35741bb8d3524160d741a68d8f065a2fa23c7c04b26851da6046803103f1078e11681e3045a1114420474380561a4c3478d268db717cc30092b88a1708ec2b88a48892f1b3c3c7876905fe223a13dc74311ad09163668806845b08b46ca828b092d08b61168d7b0bf6180424987cb045a35ec2498497103a1b6c6a0850b0cfa09ec405835706e225fc122427b845a35ec3c98daf092600ac69586bd092e166c922828904f6007c64a4793845a35ec40f85fb103a18043c98d41223a08b46bd84930bf618043e5cdb30b724ba23c9c493005634ac34980590f2636cca2092e525f51e4e249947684f700ac69588211036254c4ac919f134a477460e82a70ee61dd439e8da8845b1e4c6d985fb078e0f34300827b1ad21f2c67b85bd0b4611fc6a0838106ca302424f84a11b2a08b464a47cb84f61e4c6d987cb238a36523e5c02b1a5635a434f802d092e207c40d86bb093e082446c921b1b6233744cf834301f606ec8b58ceb136a00dc2b89607177509ee24b827b0d9e36543e584ab051232523e5c79304f61b743678d41187a227c64a427b8f261f2c13d8497113e325461e82751a8130f60158d2b1b6636543499441003e269495e804b00f206cc687489f8512125a13dc7931b661f2c6ca86bb092e12ac2528c951b0e0184970943f06aa36bc6d48cc1286609ec4ce8d41221a) (ReplayFast.packedGroup 6 0x21bc5ea4919aa4e44b2283c94112310eae1d585069a7b166c7814d3babc235c242cc42910b134e6b30964e9a6b0884b1b4d318446525215ac3ab056934be43391ba9a5b1954b334d2b87fa4402694c65123c20a844cd4d278ca2266c42d4d258ca2348e1f9841f1a31347e18e87c09a3321f44de93529a2f0ffca4193549a2b21e4a734d138266527a688d4c127d114ce2b48590875b101c2f085e30a6623c44b483ad288d206640c898a902721ec4094d059036578a681c42907a933fe20495e528711dbe3b793b2866b0e14188833499e318e49004cef8c7645a2676c3dd2dad33ae205886d2d3133a6326885c99cf10841c04ce585ee0c32671c543245d33863a5853d1ecd330e3e18cc299bf59044c34cdd87ba52ca4e7c2950e9e273c4c34cdb90e25b0259cc3951671335e1a68c6f06953356084959e991308646444cd18fd64f32667c55124b5333632693e2916722cc1d795c89997184490a4cc9aa9a10e2663c3dd2a7254da662c62f2d79330e08496c8998318ec4234cbd90f64bda65cc6112a1d32de3198ebc993f218c8fb4c9b8eae036c9bc4c97843656a264ac54d28f51dde42387770cc532460d481b3036a3732647c1a9036606746e44c8793aa276448788b12b220ec421b4c81a1c648b263cc623204931de0a7917c98eb167c7e1432f865e3dda61ec7eb17f122ce95788b3275525f60e8864712f9303e2a5866892fb13344be4c0b87c6088cae24c09865648740d791a8980322548b64bfda95e0ea25fdc3b706ed2fe618895da97ef1c7c5fb885d0bda17e48b683bb0e152fde1db83c322da17c43854bf5a8de476a5f9c7ff113d2fae1c295f897d314f48154bbb8ec2217a5d6d4a71fd52e0e3eb8f34968b14fc2a18aa0967309748e64b29adde292c526871514a12c162a18a029607195c2a18b2916312aee6528e1a94e314ec55d4a6fa8be080a533c42723e5292640c88da946f0f7487242a185424702420c4271081274e87a89a6938f1a8c8b749bd8cf6216a4bfc3f10c4e0b144bf843c936b43f4a93922493371ffc3fc868892ff24a4371938e92930f7c8d2843a928f0ffc319813d27f1251643693aa91eb1934441841f10b5235e2c9944d0b1d229e8798976913f194442b48558816088c1ec861f10ce5712420c64f23e609ac108482191ba43dca9591271051206687989a690271934312885b0cf621723f7d6b3134d1f8e31393a689c7007c02584e304b51f2e36687bd0d111e4e02381b100e51d0e88c87af11e626f43f9471d8c9a1db2086c6910096043499c46e3812e00dc13546dba1fa0edc0fb46d78c4a193c1ff843d058a50648f98211012e09aa33dc6d323f245b2089c0290dce464c4cf81130dc519e6033847a8cbf1bfc409465d8f6e16243f145d9882e218c8634091aa5602446c0457b843a490a2bbc64b0425158e4068855100d149e01d937d08d61abc41e44df8e02492224ec49d09bd144e35f804b0d26007c289825b0a4e01e41c38ff101e9149e349926c8a271afc34988a287a30b3493943bf88fa1a0c26a438f809615dc3c7438d80c24ab2189c68f0cf24eb2116c03508c9078e4e68095a1da392a020c0411545012607d81b9006233aa020c041012a01220cdc6b9234650ca04ac4ab09264b5413b8c808093010437081e300560a4411681e30082066c551830b060e0c043d587a1077e17ec1e385f32e0a00d43358d03012a43f451b81f7087a54249058049011a07d409193fd23e102562f985fb0cd600d41df83c700b60254a84821124ee515a04ac605077e17cc21e85130db5012601585fb0c02018402d85bb0092025216bc3852b4d0abe46185ba848717ec40e860104865c220cdc04103c608b401583bf0be6206c40e83cd0c02066c157869305ae54241a58491071a34fc6968cc70d7648740d788d911f2467c7548d2f231e267c21780350d5e1ba444984690926195c2b88d31062617621c6c2d72a120abc35f838d0a4e00d436d8aa3094a5c1c6a396f70ac6140c6a78c9b286250ca1c6c3cd078e180440d85f305ae542401583bf069612441bc82af07a20e3c1c6857b006a1b6c55184a50926333c666943f0ac6140c66a8cd7059e325c3ba82b3175915ee35f881f0be6206c3008ccb0b22127c8e3915f0fc6303c60586a90e2a3352248c745252616421c6c81f103620741ab835f2296336a16bc2af071a34b467081a305ae331c90588b91a5d0b5e40d881d05ad0e361e682af0056207c1df881b071a12441a592910a4f00ac1e683bf069617cc40d86010b221d12248d20b1172350a1c6c38d071e330c90588b919c90e3e40d881d035e0b5e16b8ea8871b206c40e81a306ba142448191bd071e0b5e217888e855f00ac1df83cd1a263444157834b2416542468a8cdf0d22127cb2a42af8056344435f8d13103e206c16b8cdf2a12331446c82ae8627166c9cb42d78056207c40d835d00aa471c157d2911a29066e02081e3005618142fd85f30c021d0c1578d131a221afc16b819b2a12337c1ae80550a12471c4a2910d1a2a1294249899d000a345c3728563287e34943ba8d2285af00ac6898d1105ae337c0d1835d25e90b5e0158d27079a0efc1a685f30c0254242c98cc50afa2fea157c02b079a0efc0f1834d055e54240cd8bf703c60f3440e881b0be608b415795090336010401583bf069a)))) (q (q (ReplayFast.packedGroup 6 0x125401f81191f9a487c4628e69000e1a64159811a8233007ca2a8f310a423a9403182b081ef1a7400f93a5065a4d8a034c01d02ba120c07b8f9303263f0435e8119153e3f941378f831a4226dc0db81a1133a3e94798922900d20db4a27930284df04640ae80f71f26064c7e086bd09060c4c137934900d23e942b887711e61046607b8f9303263f0408c8fcd0a423a94032831282330574241801d0a0614047348007058e3e0c08c819103420cc479842c789fe140c0ae845301ee3e4c038801d007e0c4c137801300d207244e4814481ef0574241801d0d7e03dc19288b7116a467c914834508a6123c25685030a023f04734800713f63fbc79882c71f05123e07b87951f9a0c9445a910d1a0e0b4495e89a5116e467c07b86bf02ba120c00f91dd183a0a9c3b987811fd211141864345864a4af44d2815d0906007454f8fe50d1e03d2192c15d09060c943c78f82866303ec01f84530a0613fc4e49212864b09f407bc15d09063e942898f8301ee120c92a40f78d7e0574241801d116a4af488689a50a124eb47988fe501f62a7ca07891f01ed064e03681928627064c7e08345036e34841368f828327057424184ad1f9a064c7f086b90ef609b47c18c1d134a4af413a92551f49064e1a2815d095a3f34241801d036e09b41738f83120e1a4c00f835703de3f940c280070efe04643768e69133e26948cf92bd047630641908f3101f64d5a0aec01d007e482c7f2868f03260c941988df702ba3e0c00f9119233e267c18991cf000e358c7f084ab253a3f0403692e0862705747c18193003a482c7f283311bee007c88c919f133e23e44dd832d0ae212ac189415d866237dc192801d24163f940c9868f007e4c1c8d0857125aa3f0425581b70d7a05744e88b151e62006c093813900d239a400b80b925350cc613b83259f2600740c9803f064a12ac24984a51bee3f047e68061287e34fc0038fe11ac62674886850929123cc2192c193003a482c7c986bf1fca1a3c01f93ad2caa269479892bd24aa541c6fb41939f4a1e547d282cb1f4a064c00e920b1fca1a3c6848d0b0d7e0a246fb801f009603d48c4899f133a26948cf910d257a477411d825900f20c94198840d052a06844914193851212ac6fb401d803a3e943ca81931fae00747d282d3091e37dc2558ef70d2613849c68f9289c300741a2c2751f490b4e35f82cb84ea3e4a00ec01d1f82064c7eb848f1bee12ac77b82d31f06144c1658c091f261ae41ab8fe105ce241a169c1931fae123c6fb801d1f8212ac77b826d1f261afc27092bd134a4eb497586ed1fca001c3b982c905a63f343c0877b1fd23f84417927e803b3bdc2478df7035a064c7eb84ab003a11b435e86e71f4a072c3b382cb116a4af44e88f83221a48a44d2868b0d1e1a34a2486ed1fca001c2cd8a8f0ee60d14164826d1f2640340cc835705a21d3c0c48fe10dfe49fc3b6873f105e346a373c1931fae3bdc2478df70dce1e5613e8f828dcf06b4690448f84fe3e0c24781931fae3bdc13b82891f26255c7d24675a5aa3e4a247c1931fae3bdc24984a51f823f34a1f8d3f000e3f841448fa5033648720c9c19305530a346fb419383263a9477b8071003a06b4145828104f23e940e58f83065608d47e684a70a423f0425789f8846b3e4c7528047243e39a403988b7116a467c886823504763fbc1538675000e0964927936083273bdc247806300b6019c0328f311bee3f047c98193003a3644154448f891e147e1408f82891f3bdc24784a984f23e4a247c48f1f82401c1588fcc891f0a346fb802905623f3490f8e69035a12540258079023222d40038e6d001a23121c7c28d1bee007c03180671e6251547e042b183a63f5c1468df7094e074c7eb828d1bee0a2c7d281b7003e012c03c88b7116a467c88691191fca0e3c77b920b095e3f047368199012e0ac21c7c1d31fae0a2c7d2828d1bee007c02581b700f222dc8cf832b047619d434c89dd000e0b443ce93011f82147c65842b185a2147c7348fe102324ca400341d3871e39a404b81d3000e1dfc1588df7094a016c01d86bf0d261b9c4cf899d233e44347fc8fc1096202341448fa5243a3fcc6ce42b1871e39a404b81d3000e1dfc34980cf1a12342c00f84a9281a20444cf899d05a2467c88691dd04760ac415587950a3e3f040339276871f033c6848d0b091e37dc02584a928b60e3a247c6bf0d26016c6d48fc1091e36ac04582891f4a25541658f311dee03ec4a84dab806a02341448fa50d7e25541658d9c9b5300d402d86bf0d2612c404682891f4a129416596551b3b3bdc0dc8f3099634ca47f040498d220a2413f82771f4a3e0c7c996551d7232c47988ef70092267a6cac6e31ded36460318067151d363e005847a9b1b026c27b91ea9b0f07543288565266a4bb26bfc3ff2d1901d601084a100e9062e007800b031505860788361032a05826bdc40b0c76574a6bbc409275535963288d649adf0f74110893b127a43cc46e8977032e079a64ac629192915ee1ec857a994b125465246778d1a19da6b4c3872b7935960ba95d89ac71ae4a194d5d8c424c2a6aac86926e92fde43c8bf6977710a45dd4d4f844654da6a4c4192709351e31092b49a8b21acac94bd787f22f5a163c1bb058d350e31796b489fb1a8c94a44df89fa137a6a0c72728d934fe25a92e697ab) (q (ReplayFast.packedGroup 6 0x13224bcc80b0fd600724abc315072e4e423b3c4530ece1f0ca1496d50e1a31a490649558a7a259a4a4c7c310561c34a14493787fe204a498d0d30d11248e45892cc9243192442448fd8aa24a9a464c3df28592316313866a916b188c60748a98c46461a451c8030b7d2276268917e90231c54a30480f910619b23f8c42510251ece32990448f3b0fb4920438d8db20e32271c36509c51e5662f879501eb21cc07a479598be1dfe3bf8c348f03529c10a477f90ca30da3bdc87123911dde27993b123951dce397887926a91dc64c1892117f11bbe229862902664f7c19492c70ad2159c39080b702ae1bbc26447678c52532c4ba810913ae545496347538e461a22389c3df28d254021c3c713070e0e245f74713960e0e1458946ff8c4a20f2376d6932a5105de327817704211b9e31286b922da20d41db83f90d5e203c21946b98a025982347c3db086d0d6601683588ceb5a9c33142ad87620ab4a1b452b880e4802291c3ff247114861ed8cea8a3f107c1f9862f1a31144e2d1859f1e950a1e1a88287039514260d98e1889c3005c0a18149016a585226cc3fb03ed12a61e091388937167c7de448f9282258449d90ed081621ac31d86110eee03e21e8c53d1a8a1d2c4d643b592f2270a1d6cf4b0b3e3d3a1c7c02f00b64964804951e86b70ccc1ad436d8f5e2b721add50504750d6665f869f1d650d1602a930c866304e4194cc950bfe55da192c7571ffd0c8e2a886708627105488242d58bee165a169c627254d0b2eb49965306a10b264e991c8858f1c5c15542bf8a861d3c06d83ad1a690ac690490f5219d0aae2a1861121f10aa63a788a884e30874904426f852a552a12dc3d919fd082e1e285fd10b9074e05594c926c90616313925b0f5635420aec64b254e1eac336411b8c42193cb5687ab0cd5044e2148ce881f31844439894881eb21b456440498c5e20f2013c24929450096078804f113100760128fd7003a3ecc24f804901ea007401284c5004d03d600e8fb3009237dc01080251fae03d435b86bf0d720b4c7c98fe11f4a0b9c0368185036e241c240826d000e501c7c18e971d4a011c99c88b7257a45ac8cf89a50a46232438c86ec81eb00747d980251fae1a4445180251fae00747d980491bee00841048fe501ea3a9403380f900f606440db81a1035a3e947988ef702ba0d0c13a80fb1f26341c12d82d106ae039c0749303001a082c2d7814927e21f9207cc01d1f66009472c8fd681eb00947eb801d1f6601246fb802104123f9434880f501f215c493680491bee00947eb801d1f66011c1188ef726364ce47348191036e068401b8fa525e63cc207ac0251fae00747d9869122b901de67c8210804f09bc08d8fc101ea00747d980491bee00840128fd7133e26948b592bd0a46135c0138e6903a63f344988077000e3a941c88fe10d721dec00e8fb3004a3f5c348815d06b20f4499c8f83006e044c77b4027804a3f5c00e8fb3009237dc010899f22d6148c26b80272282001c8d58fcc823700747d980491bee00943f88fd681eb01246fb80251fae00747d980f505521fc47e040f584e23f3400e8fb3009237dc01080251fae1a4445b88b5257a45ac88689a50a46450449880f50dd21bb426b8e69000e3e4c35c87730a8e3f8437f811b059a54bc3a093d318750aa61388fcd1f4a00747d980491bee00840128fd70d2201dc2958ea51e620e447f086b90ef61ba424d899f1cd245ac26c8d9484e309bc0e9c9a5257a00947eb801d1f6601246fb802104de267c8b5852309ae1fc47e0919f04e239a4013931b000e3a943d181d3187e0d52137c01d1f6600947eb8691253a1ba41378fc084e301246fb801d1f6600947eb8021133e45ac29184d70aaa135c3d187ab060e001c5de80c90e364d54620426f804a3f5c35f8674846b20bc63541d3803a3ecc15382c911923e0a0c9c2bf018d057602582ca823700947eb82d105ce341c7c940698d0e1cfa024c0251fae00740248fb2804b0aa408d851f04f23e4c025801d1f6600846848d0b0d3e01a444e8ef702ba22dc45a916b233e44349149207197e232411d91190c2a0a9c1918329004a3f340c990071f8206648069245052a0d6c2ae863f099a3df20c9cfe50d460a9c00e8fb3240e135c65f9229221a09e47c9869f1a12342c752819300fa001c01382ab0e2639a4ac691991f821b240cc9245132a0b542ae89370f65064e7c98fe126c24642012c01d1f66481c26b82791f26012c0108025093a39a4003803726d20f447f090111d49057613c8f93009600747d9875300d300742508fb2803b00747eb80690551007600e8f8300d237dc0ae84bb1f9a064c7e085211d4a074c13b8f92803b05740348df7003a08d47f2858d153e503c1a4891f0116051a11ac15d0906064c7e086bd046a3cc44fd8959134a26da11ac0691bee08d41388f92846b01a46fb815d003a03ec0dc82351fca1a3c02e8483032625447e042358b1a23f20c9c0691bee334c258815d1fad046614a83b480d304647c1806905023f5a08cc0691fae04647e084af235e3e4c8e28f310342064c1c79196832700740348fd702323f048d784af24163f9400f81931f9a08d4145832d1f49064e00e80691fae04647e091af1f26012c257920b1fca007c2538079116e467c88c811b85163e9208cc0691fae12a400e80691fae) (ReplayFast.packedGroup 6 0x5e4a534713870a1f2438952f594764bce10d8a20a5e34abc53952eb84422a4a974c169002d4b9e562886f157d4b965cd886f172d4b8e563886515894b1e51c821f14054ae6514821f13e14ad651d92b1843e2812538c54714e108ae182822a83c7078c95752ad8826036c755527582d2048c0e25187802e055c9ee422b8456404e5498c81844228ea115c1d70ca6501c93a83fb123e3204213829921fa084406f9187282a02eca9281f109b200f42f982cf07aa0bf4809822a99030c1464052a3a4422b244378ac2a44321944348ac099033204737ca930eff08a450246dba3a61b6a07ac0f50efd320672e8ac724ea39749ff83c11e96501c32983070cae519444a8a8319020e8c7378ac515262984559960314e539be0eb863322ae4d5497b84df0e6a39ba640ca8324422a4c5308abf14e635541ec8385190148861fd9220a53b089c549529191864b4a93ad27524ff2a4c93bc227144149d6967927394420c761128a04848b0c74122406981fa08ac6bf868100d149b6009800b029149563a5896699cf09741ce95d4992b09a46734857a79e19c216ec4270dad07fe203815106ce07fc47690f30fce245c49d82dd10ad2276a588c950652030c44e524f8176005a924c6130a41345e44a8d16825715a409552438f764ed291cc7350e4a1a2291bc74f17d148561ef95ab2859484e213829907f60dcc03b8dcd294e057ca9690fc80ef05940918076a0471a0481152078c4619942a58ce8a3f301740c751dd8e1a537a8edc45d0b290dce1fd8372937f4a8c4df51d1817a459a8e5d1c1063d44fe89f92aea38f22049f0496f8c22198c4b78990a3831a14343876b28e90b763a382dc86cf10241c4815103fe23b447590f3122e249449d8366a37b1914090481f903e474260acc1502a22e4a420c62710812f7e8798b93134e2f7a416c6170f9220b2088c40f02a20444b6351bb8972163a8d7c1a11e65210e9a891f123cd1d5630f89828d8b1d5442186c50a5946aea53958085bb53dc16e42c787d20b1a2b1d4930ac546a63b38c38a34b0f941e751a3871252324a4c9491051466631684d8a3274c7482e51918856206c0eb83f3270e21f497782f3267e366a8c4c8830fc53cc63ab8f3094cf109cb618a6682ef108c0bb809723e5461e9e886e322ad3aae3ab853b1d5545a6323874f01b6269c8858be8a2bf18ec29d915d899a269c06d87571e894566a86920899af0fd411f831519ad452e20590e523ed44e63278d0aa25b21f4ab3512b88160f6c8728e4a9b3b3fac32a842b103a075c44083091fea54c4b06958505e60ce46ce51278a761d5c989511d8a861d2c9894ffb8a865b92068c04f01a2237487b8ffaa21f104c2a180db2dc5441606d8ea6a20325bc90150fb81d23a9a7fdc3eb0c3e54ac0f4938b01e2008c7fd4363882e205c0e890f321da0d8c49650f9862a0e548ac50cf93164ac2095c12b2aed123e4448c6084a3123c1284adf95be4ac2812c87920093f9636c8fe4a043133c268901193363aca806c651076e0ef442e94211a4d3fe632885650c56206c41a916d0fa60edc1de8d27283e21727f9c4252a853fc635784629fd318ac90288349fcb12048f18fe180ce352a7ebc31d28e13f363158839106a0ee4399872328de2fd47fb947082b70f7410c815b0c8629ba7e0c56b29493ece10c89a697ef1d645fb4fa58aca19542de4f9390062eea736c41d0ca639b46a94df783e602dc05e815f1bed0856329941504290cd689583349f07140c6d74f7782e63dda7bec0811eef455c05ec0b7017a005a33dc84b0cf53d9e35186a11afd3d2e0fa83b727fd04f609e93d09313277c4ae95fb13113cf6316817f282a46044e14dd59a961ecc033809f294e039a4b6c87307be18446ea8cca8b0325b42c046ef8a9a1bba79bc3850e253cd604b81c329ca00bc00b413d8ca61594095813d0db64fc4a0a801708ea1eca36dc6530aca18b40ea820f21fa1b6ca0a83c727293cc614a83129e0718b487d4ef78c7a0ac238fc87926aa4bdc38f92051d7b1d745f94eb99036361c0998cb69d675054afe4ea58ca6354c20e915727a239b637182109cd318cc2b287d7027e164a72ccbbb112d38662b6817902524bc26fbd4e50419373621394a704190eae0af92f886cf0eac1b34d238c56348a6e4c6550a3d36ce8c090209b630fc420e89b49b5f0ffc3198527196e00fc54f846b0d5635fa6d5c035239d36a643684389b3b10ac32a94c12dd5365697c915727a21b8c7f54d91842e36826c7d3a90a4a51aa6b1c6230a9e19aa696c3651e79346626786889a171894444866c9a13548437c43919fd60e446964cc3a1ee2374a958cc312e9341e32592d299ff45fc00b845d0b2133e63eb88fe99d7168c8c54ce9808218224b8c9710b55334e1c885be998f11e423d867d0016119a65fc4671a8d32f643f87e2996350040b792d30aca31ae2dd8c698db20d52420c3fb11c602d421e80bb108131063128c4098bf1194231800b1e6d3106442866c987719fc26a4c1d8c4e075443f864b197a4d54354871f13364e8c3ae940b28121edc26f84d52bd632da4bcc83f06ae25e260cc80b0039303e01a806101192fe66c7846490270f141de8812962b18944474add8e9e272a4eec223198d274631383fb11c61b8c21e49c388b250424ddc181100657f24d6c28b0512))) (q (ReplayFast.packedGroup 6 0x4b8202bc1d70e5e18ac1fe9005107a21e47cd816f05fa015a7cdc7ab1a05144622e80bf0a213ce62ff850c9af31eac6bc4f038c76590a635c16f0ca631ac9524d03a80e4d825f6c6130c1e2d5255ac87917d929d64c6899311624852538c459098929b601a91fa8e27237487b92f114462ad4ad48a748d67571c562460783b25582275c035007e070a270c61307ba14aa26cd24d0172005a1c6c607143627f40878a6c80cb08ac0ea83fb00ca207432884d91cba13842b2862d23a6344c97681330c12121422481f90996029405a92e925a616ec1c68475038e3ce41c1830705f213ac3078a8b14662aa415f8a5a89d7434431c86b30cc613ac4c590f30aa513ae331898d1326257445884eb285a0f6453546b3947228bc5148a2b1466151c1ec852a89c3019432884e129fe24ac3cb806509b2138449588030cae225c389872a89c3019426c8e5d045613843b982fd059328ec5498ac5059229822a9c9a714b1138632b806509b2138448f85570e56154c3598f39001611d404084c709861a9423546b3862e19442f785bb08ea3c0a2a9c31702e63c0a270c065045613843b993430aa5138626c80650cae1cac27093570e261fe43ff899b24723d9c6bf92d10d66022c2644713a6c6194408e85bd0ada493a270c4d900ca3974115934309c2247c31e8713136b434433147b9903a0a646814713a6a626322a9ca8315262acc53987131589138651787b9147913660328651103a0fec0ea822b0cae0d042b2862d23a6182453889b505fa247c6d29263087a13640748bed09c202d49a384d529fe1a1c14e8387074e0c7c7d08e9b07aa21342928f9b0aa611d49a54a718cae01941a081d5103a19442b2862d0c1208ac48f8da509b2155c9a394ff070e0e9c5558a711f3526d603289b5068142ae29d8aac9e2f0fec21e469b8c7a58d22bfd0ab21523c5c835857f0d361ebc1ad536382e605a49275361870e0e9c7cd53578e4a43146bf47058e0a027c26a4bed92564d5c1c3cbed070d26d61fd8651085626d21c3c387180d0226044885c97db0e1c5f6535792560e9c7d34bed96160e2c5f653019b361e5ca3a498998360e24598426b97de30d43e48c2682af225ca3f4065958e247c989891f00ca2a4c0ab865726021f348e9840b0c7609ac9768133090a112465b80b525d22aac4c48d67108e1f9c3a393f70b7e11cc9029239287509ae48f806502ae09ac734863b04562aac1b7894112c2480a989c60f15554c3617e8abe84d70fec0fa826aa49f493c8ab415780ca247c5528a930456195c980872b06824d5c0ab8a3b15564c4c9869264a6272a0c31d8a732626480a0abd0c50c66206c0ea8653222a05bca0092612b5e055a9abc6330f9e04c479c800b02e6047423a8081038e256c1cb8808a6270f646bb5265a1de29828a8c75714c14406ad08a789aef102c4c5899322a222c46d447b9946a28b43898a2a82af16fc45f8067249e1362032c91f00ca055c8e987b9090b121497647b980ca49f21b7ca93147628146bb8a7282af1cac032c06507f6440431691d324ca4bb409994d10d5e07e405a92e902ae4a4c3dc811d278e493a0abd1d307f618b409981f9016a4ba4a6883171e721f440ab8475023a01bc1b781c6a4cb44048e9862d07f608ac93296a71b4a498c21e84e108ea2a4c51d8a0514e610249d5893b1aea2b1a932c26b2203019448f964904560d04a0096a7158e49945628aab22024bc2932c065123e0d04a008a3b2c9208ac93284751e7217bc2f692bf13164c4a932c065123e0d04a00822b26ae1f9c08e92651e714d5e51d9649231627944b093138cea48fe29d8aaa9e730fec0988317262522fe2f78f3880cb0fec45f81f50cae22441158065247d4d4e87b8ac525e329cc9578ab2a47f1d147f3919995662b143e48a7280cb22fc0328067062e3c0e927939e917f019403383fb244a0d023c7d41125263c0a032c91f00ca1e3c39592ed23a6121689994d0840312145514065819e0fec032878f04024bb4316813323a653440fc9293016a4ba42df4201923e08ac10086531b5a44540b7919906e615ac2b685bf016a20240ab895a84035a9c51d88bf0fce16fc0a78201156623a487b92f1158946666d685ef09b122fe77d8ac68f1f195c44883fb04560d048cc878f00c648923c7c0cf0b7e1ecc3f392531e66016c6fc81a114123bec4f640658906195c448822b0b361e3c05a80bb00ca22fc18b92e91e69256e33e86cd08d6131245fcda506811e3e9cf947306834d1455940658dc652dc7e18f3300b601946fc8f950d92491491f895b1f4e22fc1a0878f1f090cee1e4833a8e4f1cdc3938688a49b493400b53458ba628129a1c6110c1a2ad299fc40b12894ca605a93288f03109c3c040579036194c2b295fd0f661f3430486d9101248149ae84d300ad4ce622d96cea49b493492f532b88e61a22994c0bb28291f062b587c0a4c300542b69260a63700340a48cb69fdb05d47f642d787b20b5a974c17325d14c4e0fc924f816a493a986c3fb03aa0a64210881f05fa225497b93550e6a1f82985cb332607174c62a46db8c1e31322e1c1730b7601840e143c786363412135d4070ca6247c1fd81d50aca18b46d2926323a61b6c4da93f1087a138413583c700ce18242e184d50d0e1a0c4045301a5ee35fc3978894a5f7194c21390fd0422) (q (ReplayFast.packedGroup 6 0x212620a8757109214b43f3923aa74f263446e9662a71b194ca7f935d0e8e4e329d2c3f90faa20da9cad415041d4e36067902a9537434c737923f1526218454d8639262648041ed8a4e9f8f4d94520419b9cc23f1c7e48fc503360012269c63912dd066e0cd8fee8547134c1514ba7a1a60c324ddc24d007a00e465b44a3acb626ec5d3410d8946043217ac65129fe200c17a472f8e5e32a29c2d0ef141d4df68778a5494cb299406d8a3ea6eb4d8451d53698d9e16e29b1d35314754cae9958a64a6c3036c5305353934e29828adc41922b54d1e5638869157d4d1601a846aa657269c51f52d194be269c51c4d1da4de3472952d2df14c9138e36384e2a4d72b0c2a38aaea49f2ccc4348b2ca4731d6491c524d97c21d5c6324fe39fc616fa815c63920554916596886f166148e620f8d26a42b45b441b862b28090bd617a837c914705d44514ca9903a32a28fdc5d31825474e2f785ed0b75452632894fea2531a048a450d3860a00927f1c56b10113a262b28f951d1202327e7c29b01453e5601a80310b213a2602e8061208936b6308861316d1098e13181830106357e23a806e9a774b54461837c892312442c94d39802a003caef82149a570f54397926f0b792fae8e285b8831b06346e581af1bcd28c633e8a3097b7180c39749b3936623a258ed4df0b712066308860f16391cbe30095d707a908ae308860f17b500961158657004a218440c9465125631bc39790d70ee63fe43e1851115262acc5418a2117d629ca637ca9310e62b125c1cda52c652d3e5fb899b0d121d7444f49db8f324d824ddc3e507c62d3a087c311021e57b24a9c4ab093e387240cc0250e6f2a4c39ac875157d1c9626680db1abd0d261a4887510e6318a1a4cc3110de30d2125cc3710d230c2012c025152508f6b67834922f508de06d869a817f194c0b7878080cb206486e40278c562e0a012c0bf05fa009c05f822b004a3f8c9ec92d8804b08ac03280bf004e00946878d0d22421cd422a8747046e52848a389db003a08f467d96a7158e2a0c5108a3b29c20f741b08120847b009c39a823d004908de14c83f5054e1a2c12587370e4a0b3c05c823685d719449f042379f0a120c6878d0d0642166c17582e72c8a3e5423a8fc3248a254c8cf82368e4b0fd48944027817e0bf401381798cae2252013c0bf004a195c17e889702f2009c032822b017e0bf44dd4027817e0bf401280bf0cae397401386570e4a0d02288d0d717ee3af4a0444558cae2d14ae840bf860e195c11580bf112a1db496c8fe2859304e4abc40bf8a221cd40128e5d017e35c411582c8817f397418b8657112e1ce447f95890faa015c074872b023a136412480bf08aa021cb2e45118e6a009432b823d18de144444896890681144639a8c6f0e62009411e86511a5603a41a085650f561f6428880570d66136493e812d2af134ae39883f51fd64be4031926b0496015c9804c6f804a1cd4637823d89ae0c8411582a724fa0d049a2956b08a608f4abc4c6f8e6a00945c2c657112e1ce4ac48340953710142038a568e6b0c1c11589730e6a01941158657112a39744ddd0d1144248bc51d4735860e0d04012822b0cae25cc392c565112e22543eb95890c56194439287350b1e164c4cd85c10b723f0499549738cae258e2ab90d11f9d231e23186af1a71015e42580568fb31f6499c46b38aca16e403592d2847b0d247da823d1f09176e205840517090dbe36785be82f323fc3ea87cf11ad009e213829903ae0fd440e8feb0f7243a407080df294e009c05f82cf05da1ce474440d38c5e59ca02bcd4113350096549822b14e60f640bc8963004a26344c988dd1162436416b810915060dbc51d8163070650b2012c05700ca5afc3598a7302f2195c4b186390aca08ac90186630a6e009456283fd0c562aacab584531a861ce44dd87cd21a6194469d88c6804b18e4115920307b215c4241859b0e2628cc2048c0b0bb625cc21d84090c7224ec49e90f311ba25dc10290d901a60454012417994e6015c359856500ca08ac32b81d70ca6258c54d881b07fa18ac0bc8609137631bc4c6899311ba22c486c905d05ae474c08491fb013e164ca08816f1b5a4a9426a87cd09621b6414e8809251a071a637c6392d7e08ac9018aaa9537258c53986b30aca0194b5f8057045631bc4c5898d132645c446e88b121b2417416b91d3021247ec06795791b5a11b46818a9b1559340e31c84cd0a7614ba637c6390456480c5628a9b8e262aaa4b1c065144105e640d86b30aca075c329862b0c12132c1fe806504563fac0bc8d2b019e36b4952887908da34ec86889628d6708ac0328a7314421acc68186392d7e08ac86e9203155635c455995a911b62afc87682fd10f229847258ac68d6728843598ab29377504c9de48d7a8e234a20bccfeb0ca615940eb881d0c12027c4dd842b25f2522c0bc88d726b21ee2463c8c70d111c4eab58c6f2af1015e5498057039b14fc551405780ca5afc1158057285e29ca02bca3b14e608ac0328a210cae194c38983fd153605bc39585650c56015c3d992d318d61b647f5935d2b620732681c98d11ba56a45594a9b8456195c54d8d0300ae1562389d6bf0c72198c4c6899311ba1c4c458905d0aca0b5c8e98c6b23f7501c4fa51d3a6ba2a0a7c9c6511f253e6e3088613169d20f62de85b902e6) (ReplayFast.packedGroup 6 0x24aa04ac009012a30ba61ecaf50ba62f0a617d0d3181e2b144b786350c7a0d0451d8db117c5303e8698a4e98072b044c88a4c97e72b244c88a5297c7293c5628c9d14412f765d08ac6974b4dd47534b2f9712175c57347098e121352579caf313222cba5bac7150e322dd25a1ca1f26ca293204ac53b17ba00245a18ba526aa3a945f1809514c12f8e074865714ca46e476a4ba59686434c5ee860f01922e9431d8663131a237404a8fc7141d0256307863b012a198a5d2cb791cd52df6a258a0e96f328940558a5296872f74004888716f200244438bdd21a6183c7528b430c76198c5308095812a262a5a1cb7d16862f8a5beca2514a62d8c5614b43968649c45d24b798c1e18e4331898b21e643b49688b7d17e62de49d48be697e7183c9b9916917391c2638483d4938718ac4e14b7d8e9e4a945be4be18c722cfa5bec74b16f92f76004865117b3348c1a04bd190c6588a5e7c86d1e052e8e4309206974310547554b9f881636a25bdc60f224d21be435914a857f088415f42c790de0b1a3b7c86b0edd056e207815a871f0e3c95d43d190d60f42158c21d05612dde4398cb896db20746c34b4f8c2635ba59fc60f24052ce64388cde91670e2c45946db90e21b6a590c88124712c1e29d902a831b32440c64aff90f22d3a087c3e3021d0cee1fa833a95f310846734aed826e476a566c6391ff52ad60b48f768f3b10643ce49798b3625e23fcc4110ff12a6e114933e86930d2461745db8812176a537d0d3157126e62588c0e9313108459c465d8d5e1972283c3db0a0d24261ed8c8691e30f7466448c9881229ba44fc63b1ae920e61f589b8906f21c448447f982aa30f23cac21b245d082624f8208829b0ffc0a64511880e10245bc44e1a1a6292a115c87917ee0fe407a94090bde20dc394940b13365292004c009155507fe4398c4a801314ec0044161871248ea07ac3f9281220e2012c53b18410026004802501ea21cc5f2800901ea21b40128be70012218407a8875004a39bc57e8bd917c2174c5ee862b1ff21c7c802870d16824f145d140f597a6009600484e11cde00940b080f502c221cc5988b9b10c224ac32888731836262406d81fe82c321d4436886102c22e74203886d10c22ccc115898f18060e2c1ec89d3086908ae436930a83a70e2c1ec843482c305840e9822b0aca18ac7fc898f0a222fdc394900d169e1a14b1245118c7a24ac3288c49182e2ffc8ac87e70e4908ae0b081d3125619442e98c1301b60e240ff41d38ca22c6c5968bf7134e1c9447487ff0ff2266c46e940b1ff24d549d28b2115ae56a45834161972e2e34b1c862b0e3e3fe48028b370e1a074c5b94025801231bc7378009004a058461b915f18490586610800910c21944012881b1cde2c4c0b081d50c664bdc9aa86a9045645a46188bf7169e1c7c93087b709aa026c98d422b9cd258ca0b0c861125618f4b198c07169a263c904919317dd00962708b86801339bc1158511001213840b08bd90c7a00945f2896f17451b6e38a95f282c32ddc5be8b7b0c7625bc0128b6c80131444004860f17b100260b0879511e2102431e85111cde198c4c988b127562f3c0048e6902c214440cac5d317b905862888afc8013144400486130c1e2cfa004c59b1cde14443ca88f1081208ac5f380090c7a198c4c5898d132643cc46e88b1040606545a04009881218f457c8acd0c1e3c0c3318d35131626344c990f311ba22c410190d92d063224078804f02c2008c0548008832b0f7486c81952859144611584e11cde227c36d90ef0c1e2e32115ce6f0f2a23c431e84090a222a6c11586631316264c87988b10406053c57e8e8f08124eac5f288c907062f447f98bce95371444b24889f8f2a23c406d8d348a232a6c5ec8a9b11e21e547378ab510f224ac288889f0e8e2bb477b8c1095db3ffc5774ab59cde1e544788a9b057e312254dca9b1cde1e54478863d0c1e198c502898b21e63a3c3288bd129fe200c3a384090c7a183c331898b21e6080c0a79171099a14b423685be953739bc3ca8a0511e218f43078663132622c44ed84092756262c8798e8f0406053c0128baf100610941d492cb175123c62708b8d09c223c45bc4945880e4eca478c60f0f2a138473790d3080e2dcc1ed8cf0913f2fdc43c889f17e61fe44cd940b27191e565e98c211cde138430786390cc6262c87989a7170d144643c8511156908de209823689c32a4c270894510e62f944a284e10cae1e545498407128a21cc43084e1019a312c3a38639099a00945e582951dfe23c24a2c94517b225142708a931cde18e4625861107be14aa4a2c4e1152639bc0128a9b275a2bb430786392406264c4588be507be25bc6c28ba51742102c78189451b52108c0c087e725962e7a576caed09a62bfa9d9c71b01f1138654993b310da138456353b389c22a4c01293b317b239bc626912b14954ece7378a9309c24ecc5f3860f0a4200945d153b3804a13845498e6f275b183c31c91272406264c4588c45979a276e203955e89c32a4c4ed84e110c221d46cd8b1b18921ffc3fc940b1ff2174c62244e193b618e46ca8a931cde13829c6d3a5156913865ec84e116a9276e7378a9b10c224ac6cd80cd0ffe1fe4869830d169e502c9d289da9537183c31c8e6f2406262c8b8938d1fd62a6c06780cd0e8e40aa91dc3dd2b4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d147ed409181e202423dcc1d507f61ee266fc14f1a0d1a7630d86da83ff07fc61042c1a92255ec40687b50f7a5b341ea82c10e7d0a961528d9a86b71a741ad40f590f22fdc07a8cc98cfa33223fdc7fb28de502c9d24cc98eba2fd25ecd0f507b640625accb5916d51d662e68a6e854b2034066875929b6366c21581d7103a1ed43de90d707aa0a949988bd89973054c51d4c4da63a598a623c547242130ce1ca9528981f14ec9084be38aae34025ecd4851a952e8632a842b29763faa5ccc393195d2d3e18a839524f12cfe4c590f326a52c1e43c90d717ee366c06686d3281108de29d8236952341745104a898da6158a1e4c29f15950d3e1e483bb069d27fe3f58a8293d3447454042b5856a57c24c1c2ef19592606b3c8c0686c7506493d93d0855b102c45383df29aa0d8c1569460914f24ecaaf46ad8e9653822f0c92b1f26225a1d8c40923450bbe0048aaa84df2c4c43a8b2c82af18aca118ff880130bbc004826f02ae2184ac2934685df00240ab88a710c20baca31415782ae2812163c7190761055e29d82c702ae09bc6ca82ee89a747f486e42c784de434c2f08983280e260426941578cae0b1c2f08983085e055a2f0c2ef04de002432b8feb0bc2365435689cf85da4e1a2f0c26f0ca60b1c32b90d30aae1d0459490b3112e17844ff498385de09bc4c189cf225a2a4a4e7c2c721a62d3a4c4c7191865260e32b82c70aae434c06494591cc1260631c8b3f131a264c46e88b126ca273c5a444d396762ebc31c8b3f07ba2622163c2ef04de0024acb82c7181e08a42698ac4858f0b1c54942ef8a760bbc869860f13d22b1c114863b0cc6264c4588a4f07b62e7c1c4c389150521261ed83d914850bbe137800905de4bec00684270ca608444ff85e10bae58cc79e8a8885df2604868898104de2c1c1778ea50c1e2a5c548863b0cc6262c8769171220221249ae42ef960e2604137860f00120bbc3078ac70c76198c4c688dd26ca2882177c81b21a629345238a530c76198c4c5898d21da23744c182ef2b422912177c1d726ba06043ce82ef1b052dc62ab90b2969f1d0432b8b4396523be2583c9810cae2234a3f4981a47e26041378009160e3a945494b07a1a62c1c5a18303152d2d0e31d896f060630d2583c303176d260686980090c1e0c0c4c04983941a260c52149e9a80e09ba4c4c993080a0e24a334981986e33bcb3143b187b644bc1d8898084df09bc502465b8c0e57a21a4cb030cc509be13783488bc727a45ce43498cb6218486980090cae2624328842905d64f6442d87630eca2c1c1a4814d0bc52c1e32d88610012262417586570aae43448698c0f25ce311c0648e6101562882575cbcd10da2eda56fcbcd10d22f224c4c65b28c6229c9a3865b84de196a4b9cb710e362e6232dca3b12e6002432d90d10c7a19448698f9317760bac54187e710f245641a08a731b4a2f8a32dc63d0c1e198c4c590f32412264c458897321a6002432d8a83100626249668a929313291c20493ab1312290a32dc63d0c1e198c4c590f3241219448698009238e196c6078adf12de2b1462396b11425196e4c690f70cb65ac4601497384de25ca572c40b2abd27c612e829090931d2c424497393e2195c572889512e52b9617f8008952b5a8454a4acb884249024f8c3010011229e18180088feb102c5ce41af87ba06bc5a7942d11b6068c45341afa1b20f745a781af2859178e3fa85e3172d1fd643a8bb724e22d322f1c63d10c2092c49587f513e2178c46d49f18fea2d0a125c657049653e443a8c64939f1014aaf4849819e2c1a32dc98b0bc743cc9048c16858f19448e341958e9e0b1a04ac40d139d002604a8009032a49cc42486510bc336c41a0426f843e28ea0cacaab04de025400492b913e2194c5758db1032909be32d80090bc2178c6a980cf1412434c5018d5513c6245c13789ee8bc7178cb3a80948bd70a5420984cd0e9e4e622f1c5e10cb6493c31d85e10cb6025486989ef17424b1a2f0c0090cb617842f185eb0ca636c498545eb9d4a48842f545e3812a178c10f8b9c8bc7025410f865b0bc627a64348b968bc718ec04a821f0cb6434c9638ba1144d178632d8095001217845048009012a196c2f185e1249e00242f5c5eb1aa5178e2f085e3159621a44f48ae4959717842f18bd9255a2b2a5ecc21b15ce17861128b6b044a087c59b8d53019e17825d0c547202d17862f08b5990d22d92575c225141d2b665128865144527fe1128a2090934ad404a465b861600222f5c0cf1741178e56c821b15d517865d08b6a812b298404a8861001217ac2f1860b0bc2183c308865b109220fc328897b1a4a2d643a389ff0fde2e3a424c5eb0c1e434c5e0800917da27fc3078849189917ae55580090bd60254328886112f61d1c8698bd925ce293c6448a3b1b3a28846b98ac48bd717ac5634c91a1e64caa4c0d36501562602644c63d228517ae2f58aaa90930c945c645eb812a20fc00485eb10923a949714c87882a205cb0f4849a2be28ea2f5ca05012a20fc430800925c6434c5278a2107e64d940e788db11ca43cc8769171190e28ec329863b102e133429d85eb0ab62122643d50b2bce2a0a623c6331a4927fe32989fe96b3184c305966b1a4a2d624ffcea51b62311a04ac09515550ce64ff833898971d5c29f88d4812b48fc04a4c2f9102) (q (ReplayFast.packedGroup 6 0x1e761fc94e68e4318a422985652ad64fec3ec87d10e4224c204ac09514c11a1634295a4812b025453942dba97e4be40b2842b0caa549c7f5881d03ae2e84a9d83d51a3a472a129c25305b50cfe3df831e855704248bd40f5aa765b7205dcfe5067e51d204ac79d1ff619542158e5d012a03d41d093bb06123fac9a780bb10c25304a45809f0cae2b1455f8a2107d6150c3a782ab13961c3455595dd1cad02567fd879d01ea10ac9dd8feb019e2fd4a5f8655298a0252540c5cb154502564308881032a2a045278ac5012a2afa88ec879131d44066c09461014a47723cec0f51ff61954215881d03ae3fac97c8ba129161e7404f948505de46dc1a04195944628340ca8a1ea1ff06544f74a81950a2a040ca8a448a931524b7240f581ea2a4a86cc5cd1625432e61685cb183d3fee7fd80f515262b1c20e93bb0cae0c2c4468415259e2afc32b919b0e1a562472b50bd8b8a2d6a810c7eb16913fee07a8ffb15264084502502b9cda0bba810c98307da28846d28e6d2c55406650f8a2317aa28327a0cd5516c939b63188f411cda07da808c60529353fee07a8fe91ff64b8c802c86107f2539c9a34ffb9fd23fec3098ac7082a1d5c72589e512c20c7446a90dd200a27dcb5d8b04a00b195c2e98abf2d76092c5464ffb9fd2281411285cd1fe72ae456283410e2649f27f6c7eb179f151c5e74d1b88ba116c8084c7d8c720f7411386131a351dae3b586d50b712dde31d874d0e324e72125c3f904952c1e28d8cc08ff74d9457847d58e9e432a317c62f0e721f523aec2272d2d1cd61ed955485370a6c92f40f581ea2982125c7d7131e555c44a40f98ca60ffc40d81d7128e46dc6a1902081eb29cc217865701f20fe407a886128ca092c39a80cd2ace28845558b0717ee1d741138a4f281255949e240f581f203d49ea87fb24ee434c63e96892c7d1fee07a93d516ee1fec93b93d52d7e308c55f86391a37150c2954b7781ea4f5493b8d1a8ff70fe45fb822b10f21fea07acb7701e93fa64c18a0481eb10bc186877f01ea346e527912b158d31f686993d5157218dcb5f86570b96288472b8aa307ba53ac868852a97bb263cb154b518b96184c5a8424f978617445de424b90c2346ca73824a81f310bc63780f9049e2ddc756939f223e0dcc05a85ed02be55a410780cf17ba2aaa5bbd0d32cd1093e2178c6f16ee3ab49cf80a5049d2dde2038ac5140a08a44c18b770f860d0493e956b2cd1093e5628a4f1b0a2aaa07cd277158a10bc637840701f229bc8698c7d2cd103e6562842f18de101c07c40f381e6093a07cc3df087624f446e80f90e1a2ddcb5f8a21149e33b4b418acd0c720424a2c8abf2402448c29f8ab306522a8a63ec63707be5afc32b843b16ee480449e87c30b96288472b8aa318fa52745554fdb90e62da205dc131273e1d7c05d80b50bda057c107959b03813f3640f856e9f8f08a44f94f0388123c0a179c1d7103a10ac0668d9b1fd60bcc97c4fb3882642f27cfc61f102a229c45e95b72d5133fe3148cfe886b087421a4f778fd219f48aa40d1881208648e4893b127a43cc10280d104053cf620482191e13187c66d4f03843a4bfa77fc3b925853b961dc81069c3f003c005818e834b385c7cf81a51e1133c620083d485e70bccb0749539c3e254c6784e1f893212942538e1e9c6b37c40d68ef29b973b940d08dca937b38d42498e288beb00fc233418780d6061a105c5f50bfa26f41054ef98016050a4b3c61d18150d0e0e4834303850a9620b896681eb21e407a83f9019a08ac3ae82a48e0703f43814325843a0c92400c1d710f22bfc32a8d9b019a3fac3ae870510012fee1dc8bfa824f0c6c09390fe9def21e45fb8d9b019a1b4c7f44cc98ca64e52394c87917ee33243944eeb8c924572694c3e727713006a9a953f2b411e263c4968f28e12fd68c88fea8f9f1f3c7e687230e661f34a388bf491af1f5cab547d587f230023e9c7e71fd91f3ea288fcd1fd21f4c3b28bf481a7034c391873311ae266c3e78fc081a718bcb4a945101a61f543b28d28909f1f4c99c467b9a8618bc40d87630eca19eca389625240a159c7fb884f0092165c1e584f89d7b18bc33d82a128dd35d61ea82f107010ade14a89db127e0ada4ddc3ff0c664d9c4dd4bd998d650024e1c01722fe270a584c4cd1ae92bfe5fb887902ae2bfc693899b0f9a5572394cbf710f23fa490287291612502a544cbd9134d20065fb881b0c565244a4047fb83ae3fac2158d9b019a4cc4544422b90f23af411540f597ee21e407a8eeb10021fea6d1c8170aba368cab64eab88165812747c2191d1d3a9618883852c013a3e32483dd10d61d2c0904e6f87464352735c0a5273d398606d92369b630864aca8fb2824b049409a8016953b18cc88f932d26aa2a7497b4da9829e545a0abc56502ad2c26a378b0896171fac585466f8c4a222433742498492005a6cec53912f9361638d8d851321361e14a83138c920c4a6c2d43d13a92556266874b12a935d631f93e69ae71d3496e49678e9a133429e896686271d5c06d831292cf036c4b345eb8a7a191c2f54d6f8c42164a410c3eb1041354e20594b49a030eec14f9498983b0394b6e471f8e3e3072283c9a701b623bc283415b870a056a678d06b094238d2677c97916150f1e14c8421078d2c063a7874b16012aee65a8aba99cf) (ReplayFast.packedGroup 6 0x133c68d45eb9fc616ea2f1c06b0175138614f925e867b0c840488ab905de4bec1a081418aca0502189c54315850b262138e19299e529cac0821485772bcc58c41f1931643cc0f88ae683ff07fc29b859b166246a456b41ff8c6e198c3088b3083e350e44fa40f387da456a057c87d131d024650285cd00132ae40488a61012a02bc07981f1224e135c004954f03fe4b8c1f684d700120e84aa7821b21a607fc956841303a228945298131273e0a54052833c83ff086c26b800927aa28820f8c2bb0436104c0e884d700120e841f690d305920c4c9ea8131273e4a8c05281ff15862b04526881703e10c4e5ac8a1f141a2ddc51242c99442135c00483a1269e4b9c869841303a20fb4098939f014a07fc5608a4d102a07c614a81f083ff434c16481ff149d0b2686985eb14a10aee26b80090742434c15d8a3905924d3c9728a3d141620444ea8a27121e34a2164c5e31472151cb538a27202e28fa15dc4d700124e7c05293d521a60aea079c091015e03cc530809514760b2418992e314c2183c04a8237147507c60f88990867b2b245f9881503e30fa438d81f0862719447fa874719110b2651d84d700124f54115915f05910b6637b84c68593434c5128bcd26ca324446d40f3812202bc53080f305b2434c97382c909ae00249ea8b5915be29249b242d994c203cc38880ae8593135c004821f90c235aa079c0af14c2025407990d31416289c5b18a3881e702bc26b800927aa29bc26b87410cae14ec5a140af8122298489380af01e6087c555954f04363ab4b5d8ad904363ab4aa78312843f086c10f88612776107c1648ead16b1087e10d821f067a2d549ea82d8867b3ab410d8313a1a628946c38a0c843f086c1d0934f043e0b665548aad1432138473581fe843f0e849a7821b1d5a434c0ca40f3a24e024453080f3043e0b6455596bb25c50b6634a821e85932aa44348aae843f2aac10f90052545087e328851f25cd03ce10f80af14c2449c048954f01e5087e057912714c20cf410f82c92cd6009c5a942c980ca2aa210fc09514c2024489380af067a195c10f82d906260b2444680e9168a156406d8ed48627434c18945d18e2e4b72189cb5d032a1dac209863d01b608142f285d085b3024489380af14c20cf410f802705b20c4a3b5c06518a50c4e0328abe843f298404a86510a3e2074869865701d2087c2b2862902720b242c9831322f62d142ac84cf0b124d8465d421f96ba065410f876b00ca2ac23b5c5e526a50cf68698ead27aa1d0432b90d1168502be05791268673493c2e9930b10d2314210fc21f17950c4e2b286510fb2266c3b58b10843f550463140af85de02441f68a61012a195c86983132d760cf410f86b122ce02bc4f78a070c6210f419c8a0910ca361a19eca61067a0bbcb5d92e30d2b434c3288ff50e8e3ffc527433d94c20cf417796bb0682174493e95790e2604fc9c28a24867b0bbc3288ff516421a541a04313a1a60cf43d8821f140627bc504829510d20c4a3d8c33d0f624a8c19e900505dd1ec619e87b10cae03a444691048f630cf4177865701d21ec446b8b450ab2036c74f47b1a1de4c2a19ed0d305de195c328851f067a087c3588a0313de1ec4503433d85de19441a0841f103a0fb4869865701d2036c65591b720220cf45a294ec867b55e419e956a8f63459c05281fe8e430bbcb1c8721165d0ce61f6881d083e2204328897b0672111a34ac5650fb10aee51e8a39144e07fe14a89bf17a907c64e689d5125a243c18794cd057502460488ab8814f260c58b4091814e024453081f115261a5443981ff0f6221b47ed8db1060e2f2a436c86d04562dac537822b1b622baa3d8c2ef27aa31ba34ac1f11526298434a82210e23183c11b4695814e2aaa0ffc1ff045630920f8c091012a1c440f8886d225a08ac5ce41f18e22029c0488a61012a1ec41138695166e0bbc5c690d307ee04c40f880a51b0a2dca3d8c09514c2024405387110d2a434c5c6894516e51a565cd86952cda08ac5c68b7b17391c4604a8b868d2b4f5417745e587d626ca053cab90122029c430879d18dd17468778ac8814f02546d480a68a0f31542e88c42814f029c8938a610a0e29bc34a450794c2024489380a70e221ec44ab88cd14de141c2f285650c5204e416485930f86036c4d38d3511d243cc29f90f7127654044ed8bbe8bcb269cb2d88e921e6237487b893b13b62f2c6658b3b22462f0a283c1d10bca18443098b4b0a0e2cf2466cead0f631c4453787b10aca18a46d28dad134e23a4879893b13b62cec0d7882115ed1ec661e89d313b51c4611580f28d2b43bc4d390f31276311216cc6130c1a43bc5af40f3a1de2b1a053d12714c2029c8778c36814f449c0488a610456029c6d28f9b0c5215944d388e9186a20845a640a7845629bc61480db134e23a4476963311ba43dc48b89571d5a2d345dc81e703d230d44ba9123180a2ecc87b897528c21a5440a80230826074414a80a7119a1c4416c87b101e544b65c388731735449e04a8a3a9ff7260c5914ae393062b8a629d0ef18a525be2a3896e9b5358b475693f49ae727344eb90f3115e080c6d4952a974f1c5c1f48d72961f260c5874091974e2ae2027c04f0122079a72bc1250395272e31e90f321da081429293a89263447412547bf872e05d4402837d0dba16fa3cac5470f29))) (q (ReplayFast.packedGroup 6 0x23bc4c589e50576184c7a08b6a8577091c7768321035e009c00486370cc64344a758aa284db276c527426193b624fc39a42478642009c6598008804f009c39041c188222552027c9cd13ae43cc457820321e6013c10240d38576080a05fc14f2b7234f2013c301035e009c069865705fe225cb378454804f0c040d780d3074645cc3eb8139004e0d24a3994f3264e56244c780bf0cae22543c4826d095258ec9294027835e034c0138bd70382447413741c181a656244c787d70c7a06bc09c8657074645cca79834f0782091c178898b04c243cc217840912ee2254102814f0f12033c0e0827705ed0bc60d7802715720bc418b94eb16a2198a130c0d3035e0e8c3eb94f302720d3c8b983c10632091c0138ab917ae56244c590f32872141c391868904c256cc54380af14f1141e069898f131a237432b8507015e598a283c2ff11290c5e0d782f129d62d12178d0d117da198a069c0bf01a628ea127cd77158d034e18080d3049e20e440c842f0cae225cb1f81af074610a440e813107ee0c5c4ab865127b2141c42d8763299e18c44cd81f9048e55fc05b80bd05e257ba283caa50e56022c0e3814f0e7a2a0a1a4c3a3048e4fba127c24f0a0e02fc55c90f90691093e283824f035e034c09883f7017e0c5c1d190f910720f6c33a863103f202f40b9886c8ceb2a945418d7721a219d2436c07f038d141e0d780d3026239bc283424f835e034c0988e6f049d20660d793d501a7293c390830101a620644368b65237e2daa436c81911ae206406981af19c617146328c57119a305c210886c919b184c20483db0c7a35dc33189cb045d206640c82ff1699206606982ad05fe30c2156c6131031034e15688cd10722d6c1ed860d0f3a2d940698c4716a9233641c88cd11af338c62848cd9072184c156863d0b8a338c62b80d318924d9446e898d136920e617f8a92855b0ab452747d39246264a156c72114422b1415687d30c7a20e420488a721e6080c0a781af0e560e8c439c08b039120e61818a8c8fa71f4c41c92cc8fa70c0c54942ad96ba21cc17f82ad186a318c8df8c66855b0bfc15688cd2c5d0ab617f81af11ae102479e88a718ca43b4156918b0fa6305a46bcacd186121ce439963e919b3cf462885c518ad21ce0d789570c7a06bc3958a830116103c1d18ac51ae6261c55f486d84ba326240cd2df158d1feea1c8a828f3b42f45b0473da1a2239a390c0bf14750f2601d91328693316cb3b85c52a32304a19ec3152a660494170c1db0791041e9cf8ead2d2256340c740bf835e041c1a4947d084e20740eb8feb01be02fc1fc808505c2591205fc1af06920cf404280be867b041c1a4947d035e037c092865705fe09a432a84272c1636240429491067a45bc13f835086b30e8c0e54349835e0e8c1a441e191ae07821a4c107035e3fac19cc0df01c2395a134c6551cb2366a083c427035e0ce418a816d236a0e5ca99928704d24ffc88a94030bee037c09281c1020e3734019936b06a102fe18b80be867b53740af801700fe509a19cc427035e4ffc137cab903e32a0c4bc8ac6835f0c8404881af047a07c417d82fd04dd07c611e8321012206bc32b833903e20beca7e912105fa2c0c5f141f1835e0c8404882fd047a06bc537833d0672434c3fd891703e20d2219cc1af21a60c840488657067253f439091211a1a0bf40d7865706b11c860d7832101220bf411e81af067a434c0c4872124463cca390c1af06722e121acc89719f258aa19cc1af06420bec048423d8eb206be190809106b208f40d789830e420ce21acc1af05de0d644c18bc50e422c6c5988c9d1b4a2b5a390c359047a263c3d0958886b306bc1ac46db90da2c9219cc303162621cc59841af940a08f40d788610f3a0ce463741af867a06bc6d2873d0b9a08f419080910db658ac61e863d08120f6c8d191fb1f2643e498541af8e7a08f4611833d0b9a0c8404886db0c7a06bc20491a30e411b6e36d8b928e7b0ce45c183390b9a174c2eb823d0cae2d346138c2d183e24c43898c348e432d2487c8b4916d63e4c5b046db965e153439043398f6208f215dd0f5259908f619e823d0e7a260c9228819119a0d244c6899321ee22c44b7833913ee0aec9668af70db62bba4b7cae115d2264456d48cd93060bbc5718b171ff62bc4593863d12dd0d2631b83488e7b08f439e82ef10c22f723fdcda52c551cf619c823d13060bbc19e873d119a2b9c86c8bc508122b5c8978b1a8e7b08f46d2835985de58aa19cc32105fe0242053c2ef014e1fec569423d847a4b9c11e8321012221844c7962b01a60ce211ec32101220d0411e842906b2219455c96090aca1d8c3ec8d2686b30c84048823d0cae59a406982ff112d092ea48873c847b0d042b883210496219455c856508aa120c2298fb5047a0d647c2485999b2584a125c3410642024432b82ff0495158e2e6856285cf0b9c42c49bf86ba2a0a178c2f104be591a4d9d335059d251638a8f24922f184c3078ad091af2aec65a8ca5194523364c182ef014e2c8c5878ad3058e2bc2436cb0b1665158e6778b328497092c44842e3884e075c0668d9b05c6158a041c3e70c26079a037c25f010601ba434c6f10dea1a222b1c7650ac51dae87b88dd2d7e1dac80c433d867a21962cd96688f630c8418180908ed73604b558a508d2b15940eb86291952) (q (ReplayFast.packedGroup 6 0x18ac40d86fb0db2202434384d5013e5002013c265009e04c401381f50772534c1db813327d24c9c9968317041a053c0b6826d15060c441c2917c841b3cd410642ab86220e1463b426d95162a54a918a7884cb013c013813127d202949968a53155e2fcc56489d50e36257c136404f8262009c0fa83b929a64fa41db81331bed009e0138265247d009e52782650192013c0988a2105562b1c18b8027155602ac562933d0e360ce2013c1cf0c560c0c44383f327820af43d1802701563a02155c6371442184c1328aab253a4a22013ca7d004e296a132ca4f009e0aac5638a2105aa0994725834986062982132c13113be43dca30870d04c90b56b5d8ac485572a4c0048ac7055649fc16a88172d7e18dc32b840b1442073c562889112f22a0c5398d7b114e570c0b6851b1ace169c79942d595265afc29042ab8262013c3968265913a2a02027c26502624fa405293270cae4cb4449804f16520aac16a8aa918060ce64ea895f21010b56098932d16521d04993865705aa151c5b842d59516102c8cd42ab82624cb459493270cae224c3a0926b16e1099602780c914422afc527804f21a22aac32b855701561c6473e8c3f231a4b6473f41f196f22aba027c131009e4c9c164830c81fb0f64873404f81fa10742cd813103ae002432b804f02da4454a0185f90bf607c4a9d92972bba5844999826507362234811833907720dec218837684cb0e6c1f987330e460f5440f868904ca0df43e5829101162a020f8d11502da049ca018dcd01c20d3a027c04f150503f6510804f0b36195c93f80fd02da500c44a8f330b42168c7e1801d03d71b649c940fd8c262a1c4f48a78809f28843098357026218a400481f1044e2a4c20e8a8108a629cc1f18507295a0b5407e8349009e0b7c28a80a5298207ac2fb82aa8693534c20e94ad0c52075c40d83f306720f5441785150186530404c834885ab1074a5683110262114c1ab859b101618a40eb80090cae0b542c785f70c020ecc108948b21fa53040a7809d2bba0f54b088443158e1fac8be90cd065a40b2283ca2106ae07c4113883881fb0ecc07e917a809f0d5c46d88e521da276453d804f1586261c564441189a2206c0eb90fd2982027496d95dc87cf45fcabb434f801a0d262fb8cfe86730e9422342f19eba168484642d58c52003409b845d05aa522a0cac19516810ae61ec82b8826304c472e963e826304c455940698592109c0eb881b27a218cc48a83ff0246526414f83d526b201a2098cac7067202540f1813105e2148ca008106867333ec08342f185e204c4164809505eb2b1c0f1ca6103c62b12178c13105922b1c2e28ab9259e500406782f10c7629647988a4685e304c456385c515724ffc201940103e6455c05b815f27a2048c05e82c9012a0f6403395ff0b7e0e0c3f389431acd0b260f982c902ca46ac0af42c9884e3734108812300ee17dc772426da1022aba034d2f71afe1e8403441319566041c1788a2102620b2404a95a911ba24f41368a608593288408382c91fd604c417a431980122ea217ac16f062e56a446e893d05ae0ea41c182f515050b2655982c90b8a2ae4178d2cf15250b261648131158e102c31d860d05e21d7218bc00914e50bc6205863b102e0f740e7860d19da10ec2ba893b126a43b458342c985922854967879c85930b240988a25141a44ac50742e3873a4f92164ccfb0f390aee53d90e305ad0ae61c28eaa856f4cdc4e64237a0422daa098cab302623974083413194422acc11381cf0012171455c9407259e33ec53c82b9148e29a452c8c8713be392a013cc872a3900260138659046e00240138fe9282e369419080912c5a195c1648ab9161a08a4b264009801236941908131012a109c9ff963e8013009c11b832127ea02541808237061a08dc0048657056e10a415d83f727aa225c51d93ff05c50aee01393f51fd65b1404283a306710ade11b8657112a0adc9ea8ead0e8243442ab8b2921650ae65128227152d0ade013823727ea109c9ff8ab9004e58fc2e5966f142d091e4c7963e846f0c8409882ff012904c60048a3a809f291452995a1149900260138221152607ec00492b5004d002611b8ead02625bac05280092a9e013c5948247149e0fa441589d5121e0ae414a82ff14c1091e0278ac48013002497580268013013c0048236820f171455c4009804e07ec95a83210cae009c17f80090b360c2c0fd82ff02625bac75694c307da22343a08b29057a3b6c083937e846f4bcc01340af883e4d3c43e83a118c22b3a027c0272562009c9ea92f2804f013c1908027224d013e05782371b5a013a11bc2471b4e06ba05fc6ef157d013e19080270012172c0578a61035e091c09c8191017e0c8401380090b9602bc5308413035e091c09c85710c6e06440278bbd0f8651e411b8bc0809f2f2c59d83eb009e25d205fca21082615c431b83e7158a2a8c027882b193a261c3868aab06522afa057c321004e29842098247001206bc3eb958917ae1c340578da70b9602fc15d89db056e24ec11990f329e650e41c18b49181a48f4a758c10857706bc5eb859b2196301ca758c4d287102fe19080270012172c0d782471b4e02bc5eb8bb7175e2cec5de951929d62f345e0911d0f2a2f22057c321035e0e8412380af1dda4c9c5eb802714c2104c09c80090c6e172c05f820321e6) (ReplayFast.packedGroup 6 0x288a102ca2b04362842012c0251525056e38d8988804b0094102822102b62f841ec8409044247fa0adc15b063100960ad80251781081618f815b880608840ad820508120884aaf4205928225845f041f982ea446a0e6c33501b1056e0128aaa8257171462840d9880a5ae205fc39d13e100965498a4f01b200943188009039a04cc05f86511d722db4a6895790aca4bb40fc9293076e20f442f40bf839a100c204815b004a002455c812b0c22336c05f412b957204cc5408ac514e604ac7be825b196e2a0c05e8171073a071a0e6c0d9080610240ad802500121f4cb1f81cd26862b1466d8a7315662afc97887c9139a3cdc8798a831f264d4a0e6c3ff1a2a2acc55f860d21b9059e1ff8d1481b3100c0ad802500120364308863d02ce081409995790fa6073433142058c2218f497889cd13ae2584125866282cf10243088cdb157202fcb1f40d9880610241ed815b004a03640b3822f02662b1c2b294d1081218f487990ed113e4afc1028cc10b6a033c3a3957925aa2b149a98cb7054212a490293c708ee02f20b3c15b08062ae420483db158e059c11740bf817e2a020b3d0f321da09f206cc40302b658fc2cd819101b24b3449d8ab302ce092e1bd8ac681b30f6c4c5824f158e2acc31e840921e608148768cc10a52359c36081d1102e03644bb860d126a15842af88d082cf183486d415b9526010c6404025804a2a4a098c0fb029500962018a21044e18f401280cf08123374102412782ce049a012c04327ea056c09880250c72285430993a70cc504c60ad813100864fd41258be11555092e309898d11ba5164b41413182620024b5f8849181e28620adca9308020ecc02193f51442100c18b824b0c7a184c0ad8ac514ea198c29b853f05cf1d9c551415b90f22bfc39482e71d4e2ae406d815b14ad092e204824b15650b9e3b084291a2a331443c872907761f3417382f688031004549441191b623741bd969e8803293c51084030812010c9fa8ac724920dec45343b39526010c9fa84010766100e0218a3a8803010c9fa8131141a287c1ed84090c7a150cb5f92008767338c55f4381882a312a1bdd0f321da363a136c1db04d90c7e0218b728593104c06d853f0d3509f6675958a84d3246ca638d2884cb150c908424b822e33b20cdc425070104c60218b36809f052c0ec93b08087010c185804e81c30324070404f804e010c0278131264e2fd432b855721a21d040648b29013b516473e4043804e10ac32a81310086344402180270856195440e813103ae00240cd8feb02de35942b285bb1a7254ec7d280671baa49bc0738ca9013a18ac678419b804e066c00484010086099412595df297e10ac40e81d708224c02132c0430619066e021804f004e04c40cd90d10e5220020cdc0c9061a21e477b80cd0f160386a2c8e808087009c32a81310012195c021932d1e9618b409991152d8a4fa401d85950b22159cb0b826880870c041bd80270262010c07084592d890386098824b01c2159463540e1804e04c4027862b0086565c12580e100124a6c013804f0cae155c8688ab928ea03242158655297e10fca48914f0e7e172c50b819a81c3195440e81d70e0a18242b48567294e1184a3840438262013c31580c90496037c070917f0b2215a4a538085039609f4021424b9fd6009a027c027009e4be40b286550856549c7f594bf17ea4b3c09882c9103a075c00486570bc609b42ff856725de220413296c5252e57747bb9475087e092a132c5670bfe04dc22e85952b3a0b7ca6f83b32a91013e09880270caa10ac16480090cae013c1328fea85934fa416494c0853f537c8bd404f853e009c18f8009009e100420192f8882355ec937953c880710ac40e81d7020252f214fc027063e00240278401026210ac40e829f25f10f9e22e8780853f075c0b6816b020252441ea9295053e45fc8ed815e876700bcafb437b801210040138657112e0bca18fc04f063d0d3e0b695a2863f009c6cd86572602225a027c027009e4be216ac72d1ded013e013804f1fca04c4004865702da0404abd949105aa18a42158655103a075ca56948b29021b4c066887908210b560b2816b2b2e10ac32a881d03ae195cb62813708ba09b42ca85ff0ace4814a389521019a20bcaee850d005e29c42ac404f804e04c40048657009d09b6314860909a233fa027cd9b10f251d4215865525f252fc0b2804f2916162c18f8410809f366c43c94750c525b143b28763026e1174902867b28f2165c41985591e71009e01382d504da04c40138ab91e96013c00484a30ca605bc96987e7158e0d3c85580250816359c4ef90ed0a76292c5358a19039e089cad589af1f3d0d3e1368131004e2ae4329816f25a61f9c2b285bb08da2b1c31d9401019e4ffc67d8403108a278c45685350eae340c52d404f8262009c55c826d009d0ce666a89de85ab4b3c55c426d8262009c004865715725004132c265041a1594329816f0b7631ac03380e704da55ac268809705be5772136c2650aca194c0b785bb0c5231ac03380e708a6153428742658aca194c0b785bb084e3c04635806701be0f9a106c5650ca605bc2dd92d30db2075c40d91b7099e4814ab596cf18d613e4aa883b70091013e329816f25a615942dd81d7103618ac37d804f26ba049c6358067013e270a027c65302de4b4c0eb85650b76)))) (q (q (ReplayFast.packedGroup 6 0x87c048896282030244004802513e501960ca887d083e082c1f98321020201940c8829f032a147c3289668844b0654048829f0a3e21f43288191269e0e641448189043746bc6fc4065832a21f408c80910cae0894032909b0a4643442ab8025043508960ca887d023202446b88025043e4f3c0748b05043709cc76a406580ca065443e81190122195c868855701d23b54a2e8b4080cb0654032829f044a173482e8dc90a3e236c3288bde80cb0c840ca887d083e082c1f9806502034e1c6cd86d3269e4be47f582f306e20404869919d1a0a4cccb6641dd94de0092032c21b03ba087c117861314c228ec0488064845f04640488a5f15521c4451c421f832a21f404886571ae20094358821e832b2b14160822f0232025414f85cd14de2ae41508abf032a41744728a4f13b22f52160c2c10eb208ba160c22f0232064495a82478a1a28ea117ca05045e0254190824707de046420f94bf04b74be40b286552a4e3fac0eb881d174254ec1ea8d1d23820d3a117ca05048e08bc86993272c7d08be53092f5045d086e10d8a3a845f08bc08c825b1416443c50f425b8232096c8878a3a84b70fac30880911472269c38880db0592104c47485e515522a8434d90f7156214dc4a4422f94c2096c1178091147a5afc032425b82322b02123c091004a2bf4123825b0122009487f425b8122009408c8b2c848f02440128a06843f024413990fa8233087c53981fb0232220410f960d256a07ec08c8881043e583420f96691256194442d87e7140a08ae31c8a8322b228ea08cc1192d760a7c0fd8a04843f024418480088233220410f81fb1442536c04a81cf07c6219455c8a6f1256281482e88af15060c445308ac5149e103440a8118843f0c0c440809101d207ec5678ba483f702441848024812307ec048873683f707ec048946283f707ec287822b10c2091a0fdcc6f012307ec048934683f70b0428781fb015e087c0d741fb84b621840fd42c181224b9a0fdd58501290246048825b0606449a048c50f0606024429593d503f65aec2948a2104360b02295d2e30a53143caa787b08a3706bc4f9450f84b629ca17ac6d106f9096e17a825b268d0bd618582f489470a7c251962885eb096ca3142eb93fe2b1a160cac714c228ec8af8aaa84d3036c531407783ae0feca93837300ee347212dc25b0e6e143c17582f510c2143c1758dc9053e195469183212c1a096c28d82c114de2fd457a82ef15ae2bec58b8b2304d22c7a160c8610a1e0bac6e483f31b36033436981d7083e096c40e859b0581146e28782eb1b920a7ca5f8a048a1f2184175850f0a36376497a451b8a1e0bec51d850f10c20bac6b8851b155614868b48a608a37096c55f450f8cc2143a286c50d14c1143e51d82ff14c2096c286cabf2a82293a175d2e704b70c2c5498c6f10c2096ca6d8d9b019a559c3698a611442089c1758bf706220e1428687c3240a237c559450d880e331486b8aab24ae293a12dcc6f10c2096c175ca8312561ca4b1f425b870a28ec110886104b62ae453782eb149e2a24530425b9476088412d450794b2036c51744ff8e0a1822251d41308c3175c60f442d885a1c0a221ce6122163eca098ce1f02610d261a48c3682bf057c107443f8bd214b2127c547049d10d69ec87631a4d10c61f1898d2b82264a201c16f0385100642585bc87c30884b1843c78c220f6490843b392d222c406c426d84da33fa1d8c863174d0cf61cb833c8223085c088437b85de2c3a1b3cc8f1b950d6e20484348693166c4c0433f8c8e1fba19ac21d07610c7e3298cb08633059c38f40d987b2036218bc87518f90c3e1f8902a82c3088c0b042f5939e3faa15fc21924550ab643a82be85430fc4736420b877a082a0ecc1d9078d08f60c8823c81230c840484105820a0cfa14dc0b905350a7e0c88982852b13fc3bb427d8c5a1e3a127c8750a5507c636c895a82f308741b341718c8a1b12083c87b0dcd0386014835a810705e46b8404391ba43dc1274025949e100c083821b010600945628c9d15550096021862b004a020c20181070436038444393c10e1a4f1455540e18086020c20181070436184c31e8025264e195c2ab90d10cc6262c4c690ed11ba5aac9b28aa9246607c443e80e08107100c083821b008605c401280832d7615343b38ac481072afc13e81710086114c20181070436184c31e8025264e00242a18663131a23743b58083014a042414f82df28f109f655f81070806010c314821b0c26009496f954121ba2b1c530898b1a4a21f43e790f30ff62ae2127d101104105c65518403020e086c309863d004a05c412782c90691093e2a48abe82e305c45628043004a18ac1278d2515022ae2127c403020e086c1568abe82e30c2c0124107804a010c9938a208087293c5598025020e05c4004824f008629cc13e83e11476074495789cd102a0c0c5308295082624b41888a83185e0bd2127cabf04fa0c5c3e48009004a05c4127963f0e8a195c38b82a10e82434485742a187e218c40f99167087a02dc091801725d242c213ecac502e300941858abf00120094127804327a2455c51d8a73024609f41d2934f074a0f8431e81d1158e298420b8b7724d22aac1878311017a2a0c0b88419236509f617f8024849f2afc201831725e628843068c9711ba263486e424b89524b5a117ca3d0436) (q (ReplayFast.packedGroup 6 0xe9cabc82632301081604880770c7a07a41c583d9285a24ec876840907c2033c464814f085e08f403280270cae22540fd812125821d1c3f381911f4e56b41d341fb80ca4c0c03b41e99526077617f8026833707ec03b40fd92f22e0203bca0501fa009c048802505f6025431b8027012200940ca807715262aac56283df079e4c320caccb3012903f607e851b032a01940488657004a025465993eb14e503f60ca80fd0336281207ec0fd140a02440f4802681fb0404659809513ee03f450141958122065417d8026812b02440ee402794c2082c0138101082a081404a80910eae33044ef88dd1521082e102820b004e0a7c1508cac8417009c0808415040a025404887571982279c4588a9b152507ee2e98ab2804f088410280950202009c0fd820b082a0244b5f89eb0eae392c1c083e31fd223544ef89f90a6e2c1487b89492d76281a105c205012a04040138221041607ee110810103f6009cb5f8abf0a864dca105c9eb07c65afc1908091071a27f40f395c70b8a236c5038ab921da082c6aa96bb140508860138a93140a081404a8101044202440128a6f2d7e18ec1ec886f157e1cc412d8a2101222a047258339065108865bd8aaa810701940414027804e081407c8ab90b8a28149938ab281f34b3c18740278202081407c8a6f004d03e611080f91409009e0328091004e27bc89589f684433fa40cd8cb2843f019404890dd18c908161028a3a833702440cd4205812249940804119853e0194504410180ca2b1a068c6571a2d01de0488d130049019604880d10202046400482fd020201dc03280952025040606880770122040400482050122040400480d105fa0b0404881010012034439881af21a629bcb1f83311501081617e809483d30bf401240d181a204640488009103a07a42158077012a43a40328feb294e549493f41e981a20194809411980ee0194048820503d2087c0128fc70231087e03b8095123e484c7f442059422089c53441e980ee019453482211455034608080d101220be4004412b87ea0e5c170833d062a32bca9982488233019403b8bee81a3034411e810180ee29ca068c077224e01dc530821f020204ac08c891f157e0a9c31e8091144203445624119820229bc0f49649023107a6530899311622afc3bd8ac4825701dc08081e914de01dc530821f055a2ffc67c812a83d34c4c03b810114de2cfc08c4043931a114c021419ba30a00920b3c3bb24bd03e6048891f004901de03b81e901f101de07c807700ca365480940f9840a019407c8a9301222884b5f8d3081f301dc1148205053e059c07c8cac82cf01dc0488205053e08a44a39157016e0ffc9318017123e350c10f838b07b2059c51d863d066a2ff44648a83019e053c0cd850c8453081414f807702ce2afc102821f07160244559860d09a508160488195043e08141158077049e0b54114865507fa1ce447f8d430f9a024451096bf157e0c5c86e8a6113265144a3888b12db60b22127c229045602440ca806515262fb41058ab900ee18ac81283d90c6e2aac55f824f04cb0be4530425b996629ba114c229040b02441158205043e065403b862b204a2afc1ec809114765afc13242058122081448f8194840b01dc10f82050ee643441058ab90c6e0f640488a3b155610243079200845702446598a6f032908a66ca807683373af4133913b1fae066a105c09105de434c012407780ca01dc10582291525082e03b820b158a174c11582c315660a7c10f838b0caa075440e82e6845701dc56283e50122096c10f838b0ca2064419080650cae08ac30880910a2210e449e90f710521f0c14f81910bae2a8cab5834084b701dc56285d307ca087c1c5863904b61844048829f032217343318b93187214dca16893d21ee2524627425b812247f2105c2c30ca201dc105825b0716174c14f881d05ae075c55982e78c5215948db84d10d2a1644b6781090f8625b216bc2c300ee064403286570ca2082c12d838b01220c8416b822b8bc20e9c7d3889717761f9c11542d78c2202442888c0b14410b0e656807684b702442e9829f00ca2d3461385cd185a1c4c230420b80ee01940488657041636b45b485cd18163164203840517ca178460d4077940a0814869807703d208be1fd81f52c7d07a6032927e80ef081456290d31572171403b81e9045e344c55941e980ee07a41028ac521a62ae4117c6371556469498641e9843e01dc0488ac5040a434c55c85c507ca18445108ab3045e28ec32a8225131a10c446e90f7080a5abc0f4882b10522a0c08480a50e1a1f0c0b6812707ce561a112c6370c220244112422f812217141174077840a0c8440e825b0caa10ac03b821f05862b140488aab14422984203843117c10b2616b8a828587087c562820521a62ae404885c50c6e18445108a611566101c2188225844a198a12dc20521a62ae42e2825b230a2aca12dc21f158a08148698ab904b60b060488a3b15561c44530425b8122171451d8a21045f2acc1e382258b9614dc173421f80ca2a4a03bd11507f601dc980825a8417019461a4205812206560128a0480cb0bfc03241198c6e02444da40af85f60092032c065012a065443e841f04160fcc40e8119015e081497b935527a2455c16195e72b3104660328095044a01940ca81192136040208cc19510fa046432b8065012a) (ReplayFast.packedGroup 6 0xd247b785a12141024665e809081a3319c15c8c1a81234be40b2842b1fd62074313864f03aa5304a4593e9013e18249c491c10add01e624180788087298401380650c9e010c6208ac480870194013804310c23542021c04300ca009c78e859b01a2202c175876d01220ae4541409195922b0c04887d481a336545624043804e01944bf8a92804f28ec0688043004e2b1c530886701f246146c38a4e81f3009c02180d1158e219c41181e31565034651d8065197a01943138043085e009c41180d1230a4a7c3f1853710c22afc53093610552293a068c04300ca1934313842f004e0f9441180af11524a7c3f1853710c22afc5308add155502be55980a78b8e2a8a021ca3b004e2a4c99380652312010c1f8888b057a166c405832110461d1417580a7156e297464d8a7e814f03a43e493611dc5025630b87c909b613742c0882c80ef1c5c38a8bb0808701940138043145e28a451c9327231228d451f8641193e218c89f404394c201940138a9323124c9c3218043123e2afc5638ab3149e185c1d8404387ca2afc5638bd11555009e5308ac500ca189c0138077064207548a98043110a4324996915725ee4d5405284df0d521c343f087b70c6a2b1c5558ab3149e205c2ae93ed122228ec0e88d96804f2b140138a60810718544be402590f60092013c07700ca28ec1ff82c5085e020c04a88170c8607441ff82c5014a101c1ec8861157e47dc4ef89e7116248b40138a4f123e0a945554095abea4d52041d3d107fe0b1440d842f06420754041809125ee4d54012842c812321ec563408387fe1fc4563407795260c2c0328a9300ee2b14444885680ef2a4c0328ac51112376454e406580122af2021c88523ad009e48682b4804b455c99692f726aa1aa431981d50c9a4f4ca0290c50fc205343db8d8d2745002601280090efe009a012c009004e089c5108091004a434c1174027804e010c18e800880872a4c04883050049009e5108a930086009c07c96688087002495a8027a64e0652004c091004e010c00482fd00ca07a40808043035e02546688043035e024400480270532434c0418427014e2a0a032c1e900ca0f74080840b008602440d7809500ee439453d4077820207a402181af00ca184c0488009004e0a648698083084e029c4f4406583d204040218091001206bc013829921a6020c21380a7012a0bec03b80650cae5afc5118a1f142618bc3f58bcf1431029e1fa944302da0e5c8da844d2a51020e02180910012009c17e8101008606bc04a808301fa029c0488043001206bc01382fb0106040404a9519182e094460340a78122010c004802705fa029c04880430012009c17d865700ca02bc068862f147903463098043035e020c0688101012a28b45198fed1471034602180910012009c17d8a2e815f02440218009035e009c17d86570106040404a80652a3202bc3178a84815f024402181af02020254a8c8083182e029c0578043035e025404895190f2a29f2057c043035e025408080912a32002401382fb180e020e01380910086002414c81af05f60fd403286570106224c6868d0f1595029e1058077141604040488043001206bc01382fb00ee195c04a80652a32029c317889329b22d2a053c077008602440d78101012a546403280a7168e305c3078547046e4792053c043035e025431b8091001201dc0138421062a0e5c041857316ce433c5ab408390360764095404394e6020c04880a701a23fa47f9861300ee02442cd85cd2c5630e45988629008607fa053c0af0106029c068819b02322a4c56288551409046603280912d36081408c8ab90e262b220cdc0d1014e020c08081dd033602520eec091155607ec5f0419b958a07ec11240a7832a0d02041c1dd0202020c0f3821f07b20e1c5cf819b127a23741148ab9014e08f41a0422980ca158a10fc09501220aec54141e78106079c1c39633043e066a0f3c0650122009404a90d306923062041c08301a2184c080863b0122079c2058c0b0682219455c82ef045208f6a09927c8453184c0488b050eb9079e86c96331572501c0f3821f89462c4a0f3d0d9157258cc048837b0cae0f8c309863b00ca225422a95790212079c2088a2e8107024401280d10202009c549808305fa102c309863b012243443ae420580ca173459941fb81222a4c20584311589066e03280910cae0e9ca7d40d180ee2882041c2fd0105029e14f8077012a29bc05340af812202bc013407781a201dc11e8a7282ff206c32d40d180ee0a7c013809103d2066c0fd821f020218ec54d893b127a43b487b92c10fce034430895010b9a1f0c55c95fd0aca05fc8c0937681a3034456241fb840a28ea068c02700ee0a7c0f4809103f618ec54d893b21da4b043f3819b128e08a455c80d1043e3aca068c0d100ee0a7c0cd82291572504c1028191165d08a62e6807683f701dc032829f01a208a40fd9413290d08a6656807681a307a403b80d1012218ec114422b927608868768d44843f037cac040d180ee07a4068838b01220ea44a0896100ca319c308821e81a302440328077053e08840f4842f01a108a61c583d90242019496c4205840a082e1808026840b0814048807703d20e2c1ec863d08120f84067857b04162ae2110c0650625082e048806500ee0a7c013958103d20e2c217823d0322195c44a8fa708aa))) (q (ReplayFast.packedGroup 6 0x4a9c041879f1ac601bc034808110861d1456291991546293c5598aab08961c6c83f408380de00e40348065004e2ae432586270cda4a9c040888f0106028c313856527d23e545b684848107452469f88a280df022c01cc065004e2ae4313815d004e2ae4032806f033600e4034864b0c4e19b4040888f0106028e562919914762a4c539840901f9020e0ba91491006334a037c03900d201940138ab90c96189c33692a7010223f44548165111e525c1dc8ac5233228ec5498a7300de10241c1939101f900e60138ab900ca192c01c8d63010201a4454819b03e604740b3817303920e0c037cac5233228ec5278a93157e29cc2048836807301940138ab90c96189c33692a700721e942aa80390516048a01cc065004e2ae4313815d00ca020c0348065004e2ae432586270cda218495385370102075447e8165111e1d043a2830d08523404091806f0376479c21e93cb014a00e41dc83d710961f04a3886b508922b1455f84ed155501be04080650c4e340403480271572192c33688fd111e10a440e811d038604bc0378017073a05ac05193ca82470204032862700d2009c55c88fd0c964a9c0b2830d1a0219b4447842910c207240e581750212048c16283d723322a4c53981cd1505020e0138ab90c4e020a0b5c0271572192c04081c3025e07540f6816a82cb04cc2b292ed04fa12b42dc41238c4e009c55c92a70102075409781ed23d21cba01cd29b007213148f485af1951028e0b285ff014501a69e8806922ae048c0ca80bd80fe02f20cac027157201943258c4100d2189c04580838aaa4a9a034c02715720754032864b0c4e206c953808122ae50648f486090ad6156c0528c41004a4cb41ff853700d206543708f670fc21bfc386850501062b1c55f83d1155501a60138ab900ca192c620808100d20c32041ca97145e2a3454588170105065603280271572192c313866d032a0e0c0408c41004a21841ce8a930bb606ba0ecd0c713ce22c434741af90922b1c21b893b21da431c55f419580ca189c0138ab90c964a9c62081c9032a2ad42aa419b826653449f492ed079202de0f981c3259202dc97441678c6202f400b816703ed06568ab941927a2048c8c3809b265a18cc40d81d503923abc2638f83098905b6281935082d75a4406380991a5505963288400810302040138ab900ca40240b990b0823b048c0b481c281030fec0138ab903aa01943259009002605cc0408299023a019caff85bf0b76180494682e91a550476040829900ca009c55c864b0c4e19b44309009123e4a9c1fd816500de010417e8027157205cc00981d5111e440c08e8d2a80df05cc23a806e810301943138027157205741fd806502ca189c0138ab90c9619b48048173002600441b9891f254e223c16d855501d202048c382751abd0476401811d0aa905960138ab900ca40241fd862706e6247c0fa88e3254e192c864852726ae206c0088027157207542aa84d5023a11d404081f1098a3d9ca40415f92561e5c8a44027804e04069eb8064804f009c53940918c9e299a013c02705fe0244080811900ca0244430810102b20c8c01382dd265a455c9aa91d7014a1c34563815f1722171c5c4415f902e2acc5558aa30aba18546ce4159952604ae563886b157d04665628a9310ce2b1a082c105023221c44338c64823330c44318c36820b318c633886b18690406048886101a31f8c032409181220bfc0134091804e0c04032809102020344411888f1526354408240d1820202440328a9301a2009c16e8105820a2e7415c8b80820b2a0c7528ac6820302440328627004e166c012864d020a04cc8c281f527d24a7c1eb8101025614dc5418abf149e0e142028717234e046430d85950a062aaa095c101020a01940128627253e14dc9f480a503ea0f5c8c281330c9a0244013859b18622edc38b81190b2a112428184ed184104663e1882713aa26c43c287472c324782082c0650c9a00940488627004e2b14549810515661f245418a3b080a484c07e41059566102432181d1102a20740ea855d0f92185c95789cd126a132c30481050f7203f65418abf149e0e1441b409180ca009c78e80fd02320244549812b172e2e745c892af029b08844e6412b95662b1c2048643255e273487692d9108d0466313932d0266223c33685f70b222fc4357929315f21f72048c0910232455c5624119958a03f403289bb004e166c933839d023202f403f95332c3a091405f4119804e097493393d107fe206c2108f1d0c4e166c0ea94971a0252646d78a9d05ee207c04d91d50ade182417192c50cca0a148a284c302b202fa07ec0651e3a28ec03287e300ca024454986430202009c2cd8a4f157e04641dc83bb01fa04cc09393e9084209741ce91072cbe0de486a81cb017a47541c782f681fb102497889cd21e603f208cc7170c860744326881d004e1084313859b03aa0b140fa843d014a2acc091855d0f92185c499955b09960a4c7e68608820301940128ac481fb108412e839d2cbe0ddc1bc814f23aa44dc103409185f2009a021c009178d009e03293d714e6009c0328043012103e61db9496812325fc0c2830c8087166c013804300ca02444bf8f1d0c9e208c1909009230a0dcc008816b02be019c07c80fd0202219c62a410198260ae462a40fd90462b1c43381e281f3166c405874504d6) (q (ReplayFast.packedGroup 6 0x25ac55c44ef9556293c38d8ac489db29cc5628aab14422acc9ad8a4e89bf21ec6b844dd8a964832055c0ab0e3613ba26dc3e1184d0af61f782bc89a74be40668d9b1fd610c427f44c9a516202c54744c7943a2aca262c8bf12d50c261848f2e894f129c7dc844d1f5912f645c827d1f5512c61fa8fc489573ed445c8fd8894f37fc45c8fa8894b25ac251c5ef117e230c6ab44a18c9a21fc336449f90fe0c8a24cc03508ca12563108a008927403c2269000891f0fd483c42af8c9609ac1578244891b0b9c241c11d00c907de0fb8f2883e7120c0f9444f8906113a0f6c48303d911c6241847080f7120c03d448989422a8a243c5411545121629c8aa288eb129c551446f8b9e2a8a230c48d154511562448aa2889b121c55143d189562a8a13ec4a51545097612e83d080871c34021425384a609f2128c64704a1076620581d8863b506c18e42ad87da0ab2225c61b1289055e43d8156888721ac57241cd8c56073218cc42f0071009601283188573014415c40f98f0e03e2012d3d7004910e62478064886316c492141fb8d4a07ea08ac651022910b61c49694882b10846ba44138c82368a208c62723ce00c44e4440da5165adc1cc44018d4a17d21ffc0131df109a61348a3c87eb126455143e78a6a179c29843e3a5a615945f543e18baa2a8a1ebc5650d664b4c0b4826c84af095c9d443d19eb2168c84a43cf8e121822152c64b05490f260c882ff26c20f248c48ac687932ae494088eb124a28143fc85c91b3e29cc09f8ab2836313dc8db41ab836206aa1e3c673254d0ee62d785b509f101b636e806d0c9612021d8ca9307530e2c539439f945e085c50a418d8396063450241978386065a129c1b3033a3772103d24d040e094a1ccc95309922a8a1c7c54515450e263128064870311bc551437b85d62ae21bbd25b00c90dce6b1806486cf193c032434f812201921a4c8a900c90d062a78064867f109c19cd1f300c90cd60c5922686630a7c5024293898e0a4a194c7af01c10c9e2258aa2863b459401c418183024d743d98c692bf90c5e44493cf0cdd0c4e1ca8cd68623102c9d5893b21da0e2c324857b231623240a787e71a0e2ae20cbc19714090c3ea21818a861316847df42fd899a0cfa179c21914450bbe10e822314150aa61548a2085d3119cb79846485cf2e5451d429385262a8a171c42925f90b867f782b311ee26a433b425b8c3e096a16ec3ed173107a643181e885570aac55c42db910a34ca16bc88b06450b5697c80631fd5028605083d4859331947038c168587242c0a342c18d025bea15fc25724650a5e40d829685770e9c15042b7856e32fa15cc6c3275d0ade6a3803f2d910ad615a8e470ef2393215ac7750efa3942156c39f06950aa61118a9280031b1c00042a5a54219b2150c745028e0e348cc8f0a853f0e24549429d87f6538a14dc7330ea50a668f88465006a071a149c293094e12942468e2a852f20740828040852726f42558495210909f66f981a11e5909d67d081b71be509ae2f78eba84cf144c8294263884a596212ec59f0b423d8a0d6c3b729d1065e6478367035a065c6e9425b8e2a22ec40842538e962f9a128c0db1e8a3eca127d1cf08ca444402442498be23cfa122c8bf254d022632683c305320a740448432847b0f7410c84091192080c1c188e919aa072a11bc64d101d08be2b2856d029108a6441892a844f192c6854225896a4e0a110c3f7058a028c7f586e325f1087e30f8c0a842b05f4907420b86aa11f423c829b00160852103c74d263d07d63388b150cd507a615b898682fb19f40be41b196ea2dbc38b8b8e835725cc5c5404396524c140fa80430e3207a20aac15302aa2dfa0d3c97f00c906960d281ab1be2069c6e741ab835606c477942058e2a21c420488bc83ff191c10141fb897a48c202ac055051a3f4a02ac2891f42016c01881fb1f7a09dc7c781ff0906127c04695091f5e09fc0c88f2d24160d547c080551fbe1b64196937b003907fe1448fa103f63ef413b8f8f0d7e07fc25a84b11f923ebc348921b2caa267c796916b0dc6450473241ff84ee3e3c1448fa12a1209fc79696571f0107ee35e827f1f021a4c24986e90d26016c35e899d245227ec79681b901f609dc4a88f8e80030d7c3d787430fe600044e28853248d07de2d08fb882af1594312881b0c96204c7fc81570c121c04806899b2c4a4e8c36a82128013002427d41f580122a9a0f9c0090bb907b600485de83d3002462e41e789e619720f1c4170c92330c4ef88e92316080c3f38cde83bb58f488941cd82721f5c2c941af972a28fa0cdc21d14550656549816b843a28ea0b3c88f1b3e22320b2c0971141048e43f892a823b189c88f8038822f191c22141158ffe53ba085c64b115103f64e892f881f31a8480d40d78c8e0442058c4290865028e313875e812b220c338406f8c3e20540e7806e8127086430f887107be205415f96a911e222f449d893d0f8a1f1c387871512262374a95810b022a0c9c49680930162230444c8297132a035c3a48252810754845d5406f822e157495789cd13ae24d445780950c3101a60138ab9280203e49ff40398102009c55c80650c96189c336806900723974a0093ff111e0edc6b194968073019431380271572192c01c806f0106358c05185651f2a1212051c065004e2ae432586270cda) (ReplayFast.packedGroup 6 0x2b6824904f051a02b2089c28d022614fc479835f0d8e52aa0cfc6f3036e4d341689145107e018c42586a70baa007c002828b0d4a1a8c37a867d0d164e0c1aa96b708fa471413d859b008a067c1008901120624148cf8985257a08ec19690551e9a415c36387af06ca1fda0cfd02f207638247a3903d033e0d840f7420184aa0964363905706ba3d720dbc6a70baa007c002828b0d4a1a8c37a867d0d1608049c18355238a09ec0db848b0af20ae47608ed119e63a422bcc4891c110ae615c84891c71122e819906f05723b1a0dbc901233e08ec0db8901233e08ec48292bd065a122470a432d865a38ec76987931f9508062ea86a50dea0a342f041b7adb24122031c06504f2007c14585d50de61bd42f380628347177c1468e088227001413d82012232412482780ad815a3852031c6a7000a1a94351867d0d1641d481f9059005a08ec479910d00c6044c9a682d10332423c9c183928227044c06690b501d20ae476a4063a21a1a8c85b86a1216619f434591f5216a1b0c37e82b9132a3b543d783552172423cb6f9128803f0a3413c828b0d4e1a9435086a30de61bd433e91310c1a018c80396b708fa47142f28d47008a072424581a30912136c7cb8f791f6206dc00f41a38392136c6f28df50c22378c6f48dd3065a15e40d1892689b7281426d821d07c22e42245c1c911060bfc8fa82070c1e094c13940638de60a2c37a91310c1a155426b86a70d4a1a84351868b0a8e122c03185e50c26220c17f91f5040e4dd43074613952628ec173821d023a2812031c28b0dea1a9c35286a10d46018a245c48b009a012c3099030891717a430980e30366411c7fe801f803e122a031c5e909ae1a2c30980631c09183637a91310bce1a942f8828b0dea44c42f386a10d46209435386a52d6e47146a3860d0c324664b498c330c5215e45594629a06a26fc82646199ca6122484145e78de62afc30c887110c62a4c2f38ac68c331a8435188251589184e24486130bd1178e14685e880c7188c04b867d06aa135c340868b0c2638446fd8e1b036a0cb402c921726f60d5c1ae8e25101a375c03185e301ce33ec5024613889a15e46fe91631c25151e2a3848901c63ea2308cde709123e5a307cdc709123b2a04bc09f012e1452228c02d08a118367aa84891bc117c62f880e3091241a22f8ce33089a389a2f4c5e91c46113471745e981c6122483245e78de613c417f934c8bcb4e3c7f5928f0dfe223a2f1d25323061452288c6c70f5e14422f0c5e11c3a038c82f45e18912113471445dfa06602b481b45dd8df63ac22edc8610cce33a22ebc87b104917563798abf0dea121a2e9c44b12721762138c64704e1173e2fa92990cfa056c008847c8b033e741448dee870f0e1c1d385808b9b0f6478145cb890e4c222e3c86b16250806100908b1c7602b4838451386fe144a2e2d05b2052391c84c80f7218516d680f8eb110bd169e41786ea8aaf155c6ff83d11c59155e72080e32121142684c80e31c8d13be2778e2111723902277c48907a241da050c0a10c11135626a8e2d089a388226ac48901c6418a25ec57b20ed09ee0028d37005a3872100c20120ca09ec7114201994e0802212c7a7052509d61d383870a1209d20adc67f08b6135203bcc3500ee2ed438b815b18910e7e6ff8dea87270e4c83a84751c4d0e4e1fa84891c7d060e1f08ab282f7165c0328623096228140c183930c420e240bd91b1118e47c411684ef1c6905ee2cb8065096228140c18393085e0e241cf8667125605ec08c84aa87db155c6f7417b80ca0e7c333892b0b2e12c45028183072610bc1c4817b023212f47da439f871201940c1842f0ce2165c2588a05084a0e4ea0382ee8307019431184b1140a18842cb85b5280e0e7c20c83ed072659fc2d381830b8e111c33385c50731171e9af82dd84fe0b722dac5b500ca12c4502862109b516d603286210c460e4cb3f85b501e517161c983ed062a59f4185914f04f235222dac39307da18841c4831510c2222c25581dd05020d322d3c39307da12c403286210b2e0e2418a9323100a52e4ac7935f01e6199c44583992cfa1be225ec4891bf1109643084ab0f4e223c2128803072a09e48e6417b896201943108597071217b42f784a30a3a05ec2dc85932ab2271cabe44b180ca05d41cb84a3039112ae2558667097a12c22ccc3971b0609dc0e445938bda17bc2c945978c4e01922c9d25d0b7114be1c0852e8b0306247a8457b9172113484840ab8c3a4d9446780aa8177178c7f080ba8aeb0194311924a8ae70e0455c456389e64a622a8c55100c9158643395c685e30bc42d1859f1ead157e73a8dff1cf515762a08e768ab3391445c8e268aaf22e46f4454d8a9a3b1445c8ecc8a9b11346ff8ec88a9339146ff8e328a8f37ac2268de88a8b038c1e88ecc8a87150473b844d1ce515066ff88b91ce1009e0138ab88a7f41cc84680ad1c7914a604d8528840338bc1008e3a8a7752448a745398f7a201a29acdff089a41ea298c88f020a38cc2cf8e548a5738c42268e248a5313dc26a4527812e494c97d80e68a47192c8db451f8cfa4e0a28dc579262a252c8c781ec8a2711fc1be4511868a0d942cc450f801611a2258c4b11f590eb6b5684d284cf0eb42d082668a1b00740d9819d1bbd0c8e191806485af0b5c03244ff8ce2019227dc627004e))))) (q (q (q (ReplayFast.packedGroup 6 0x193640980648c9731040324643a746019231ecd0b00c9041e08380648c77341c032411b823601920c2c18500c910ce219806482bb057403246399aba019231bd24b00c918ce47a80648aef15dc03246318e3a0192317c6d700c918b66a880648c57351c0324629a7a60192313cb2b00c9189649480648c47265c0324621adea019230ed38f00c91866b5680648c274f0c0324611a7920192306d30500c9181649780648bff4c4403245e7a1920192162c2c500c9146628c80648bbf454c03245d9a53e01922eacf1d00c9174e95980648b67479c03245a5a55201922ccc67300c9164e94780648b0f1f7c032457b90760192278c4f100c915e632580648aa71884032454f910a01922a5c87f00c914fe32680648a7b21ec032452f91160192296c88900c913e6441806489d3152c03244bd8cda0192258c66b00c9129633480648943199c032448b8cca0192243c62300c912161fa904688e711cc7db844d1f5511ce23083f51f5110e67db827d1f7110d62308dff1f89076643581d885c70b8c032442d80ca2ccc32683d388520bf21e6cd5900c90e5e8cc8ce6835306a471a435180ca17ec1e986050c0217cc33685db0aa22e8c40d881d06a20c1417f87410eda081c5948d9886a3019440d85fb0be619b440e83d30c0a18042ed8551111d0d1eace91ba80a72afc5108ac500a62b1a19ed12500c90abe79185a11f3107c62df846f1571047608e8aaa814310a421a409982de4112015c74523d20754a4c87410aaa02645ed8609079a00ac05085b9096611cc25686b50ea1028689481f10ea220243dd80a0848b1aac9a240fd81fa3faa0fcc56d1aad05c62048a4f1e1228820b1c0bd011607e208ec38f157d037685488b920e102f615780bd23b2047205ec2af10c2010408e80dd02ea192c33381f9073a34ec0b190451aae00c40b885ff0ada013c01c831d061602f42aa401f873a007c12242af855e0bd69b68064855f05d4157806509f625ac26281c30392164c25888052c4e11f2157c17505371294032429987a2122483e411d823a13fa122c12705ea1be208ec175023a09140e4859304db4a9c032425b88ea11841fa8e1a848b05d40bdc2af00c904760ba811d073a34ea08ec175023a056e1228064823b21840208175100a16cc2d6847d0022002c0bd8399023a070c0ad84f9266a089663c806482b747c4233815b253105ee3d38127803e453a08ec11d1afa0f44641411d88ea09f464240dd80ca04749e1822501b90476032864b02f6047406e8d650fbe1eac44740dd80ca05ec430804102ea03743a2411d80ca0474325817b02ea1894442882f106219ac2aa812703f2093c12d826d280a4e0c6ab424f806a093a136c56d04b6537c017814b073a058a093c06502f6221432586250cd615544308041024e1594884826c84b701940bd8861008205d406ec34301ba53c20bdc06526da05ec1cb83510e8905ee9928175094905c60bd896b02ea0e5c69d817b254e16fc3fe87bf12ae05c42aa825b0b32223a12dc29b085905c60bd839702ea34ec9eb8f1d0616192c9538d630f4a0a6417384a681bb05d432583971a7616ec2ff85bf02f612943df8957068e4e8419e815d072e1db413b95291b060f0c447870b281102a6029830b157d014e55583eb10c64e2c4ea89b112be27348b890ed0e2a205430e81cf099a176429e874b0c8a096c89e81711c962fa427489350f0614b405484550b4a014c06e88cb08e10eb643d8625103a193c0eb83ac86334f5c18c40d38812034a1e7cf5b0b46428a1e4c487157d0e6e3d4835da01601921adc74b213d0d46312896a844b4aa4325817507365b4c96981c90db2089217ec01f1a11037e06f8db284e34324a2c418ba6ea3a8a0bccaab0a6e048e7758a60804b0094055cccd00c90096032887f015613ec0128a0481b701740c5402586ba01941a88409004a09c44d38da10245009653080650a9e2aac06d88ed115a0d440c88065015646241ae864d10fe154429b82fd0e4a0f3c3a387e715724e6c012833106b605e4542435ba1e624ec1ef835a86a301941a880aa82472ae40918a5681570f243a380650c9a21fc42e83b70a9e2aac18380aa879f190c06d84cd0a5d02ae185835d00ca153c43f853708720f3c5078b7d14821874266968301562384531895f0c4a3a1a21ccc4d0aa50f3e5108db1149d0f2653080650a6e153c1ae82fd15550d76185835d17290d8631084a086bf0654502435d80ca21fc27d8a05043a01941a8d18915250cee444811c81034f5c040432daa3e1da2181ca371c950ae62e48ab284f7220ca8842598c8a3382089c7411652044a12ac587262d028605083ce84a301948c48ac700ca096420b864504a22a0c079830b10c222245558abf158a1c54670425180ca4f5c50282590c4e05441e482551556133413d8a61022e094455f88fd090909ee0328519014a0c0c20d8abf0872174c5624259834e28ea12ac25500ca46248a88ac684ab01948c4830325b108ee10e8a92840b207432a8608840313cc01f92992cf507be80e8064836f1e442aa4091810a02420c5c621011a3a240c541a38d96067e00f86f8822715ec25e8dff20c502b61a8833b0a2d018e1738a2114762aac54982051589007e13c8063003e0a2c2ea86a70d4a1a8c37986f5036e45149a6884b05a2067c05681130345) (q (ReplayFast.packedGroup 6 0x454c809701fa121c1b984bd026a026427c8469228a19f49c182ff01d2081c0aed3751d9d03f6000808b010a119c232851f01f904d604b807f00022a6404580850af202640fd822d239e11a498384d7090e19f4241829704da4e0c0b684f30c0e04d474b82e71f723ef47bd8fbb05c2397a09ac01709b2138418640998b4a0bd42b2855509e6194204bc001011615e4967816f1cba4ffc5ec829b076e1594127822d06e6223a028c3f520a1013e2bc8487097a09fc144807f010a53d497d809902de50040df80970b7d000613f8289051a04d4045807f0af20004253804f00a20c1c17c830505ce53d404c816f280206fc2df829b0946155404bc0e72742025a028c28d026a0004027808b094e02142bc805102260dcc17392fb0619044e96782ff00ab4dd4074854c80a30324a2c855c809f0a24045807f0b2e020424184fb24ea474419d815d0225000613f82770512022c03f85790b364b84193804f0c7a0c2c96784f105fe03a49ba88c32706081cb1e8ec31dba3afc76f80011d6d013e04588c305120e3c0dc8327011601fc97084c50f5615540428579037216f43008483117e4fdc027832100fe15b400b84c504fe09dc144808b00e206449c186b700aa58f4417809728021364173830d003a0b441fc8abf095201442c088b91f2d12a67c68f8b0eea3e3a1fcce9b1d1a486474c4055837215e42de86030c02131424181bf2d2652a41739573111e0fe447f83d5061a12a496c8054871f022c0428579038a4ba42d7838f06e60a5c0ed44abab5e177c3a2438f8af2120c193808b29ea155432593832c7a12da193c08b0af2159406a81b925210146028937a848b121c2aa4135864e022c122851b04d62f642bc84b10712169416981350e8a0b9c8cc8fb0848b15e425883890492018c33685a5048a0c2c5558ac5071e2afa122c4ff10c215e4258808b095609ac5ec82448a3709ac18582ca864f0924031866d0b4a0c9c55544c786160b9a25bc2e7098d12be2ea82e687eb22e482341f5885e0b9a0f9c1f504fa07ca0fac1f508c20fd483041f583ea41aa24ec49d089a22e478a449d9e2237fc78643b59bfe411a1c7c08b00c6135c1c78715045a41b4193c08b064e2aca0fac44d210907ce6ff88b920bd04d6140827905a6018c2d281350d9e19ec25784b704da0e24305857903ea39744ab819107461bd443985b705ce15e40fa883f0642166c00e851b0cfe1f6c3d681f31bce31cc6f241f3876a3dd47c68f871f12127487081f2876b1b1c3f683b503e519fe7c88fa3138237d228dc7c31f825a4c34495730ec63a5c9ba8dc30a363a7233dc1350d9e067c305c7a709fd16ee2a584fe8b3b1c5c134428794762b140b88a92826b16942bc826b0b7209b41c489c7026a0e8c143413585a615e409a826b0b7606e40b783c70986123e1738546878f1a941e3436f8c8e1ab40698a9683b7121c0ed9134859b2afc4388ac4859715e40cf812726d108f6354916e82c7159406a40dd81ba09f4247411785220c0448341098af2599207cc19f024e0dba031c26d09fe0e24243806302121e6c518819f0cf613fc1368389090e042434385a500c619fc3cd8a31033e130c07c860b05a607248b0814f23c613fc5558861157e28ec51080530c8e045c27c82e3047a2f4a084c26d0b4a018c33f810909fe1c3416983990372056c9d08163059609fc0df416384d615e403181b90b76056c36c826d090e0e24185809502c644a42ce8808859713fc430826d07120b4c1738a2118e22b12122c2d305cd06fe0dc81bf0af200c497d820f0596577c0a5406380c61a2c0e2816929ea09b424384ff071209243438245061602543a08a3105f61cec34a8087230e03a41668fce8d2b4e0c33a4693860a1d02343c79b1462022c0cf424584da1694031868b29ea121c12282d3011613fc43086868d1709b424385a5048a13fc430826b05a6022c14783a517b21a1e17384aa80c7070c0e5816f04da121c1c482d309fe1e8427f84450706018a179c2f3147919fe01f91ac8cf706ec13685a50cf613ac4d6467ba35a26b2031c063157d19de2bc8588890b19dc23084848cef4124226904e8ceb081c33a827d1bfe422233ad09308c2429a24ac4e7189103f6338856503721252032c0fd00c907e60fc8064875b0eb4032431986320192138c27100c90d861b080648baf175c032433b8676019213dc27b00c9020604080648bb7176c03245e58bca0192048c09100c919ce412806481b7036c03244ab89560192251c4a300c913ee27d8064893f127c0324671ada60192262c4c500c919be6ab806489bb13740324495892a019224cc49900c9035606a80648a47148c0324237846e019226fc4df00c90c5e18b806480db01b4032410b82160192208c41100c90c4618880648cdb3c14032466b9ade0192334d19500c9199e45a8064854b0a9403242e985d20192169c2d300c90b6e16d8064856f0adc03242c385860192332d13900c908a6114806482af055c0324227844e0192331c8c500c90f1e1e38064811302240324661926e0192135c26b00c9092612480648cbb242c03241f583ea019232dc96b00c9088611080648cb3333c03240a3814601920f1c1e300c9025604a8064816302c403246579086019232ad18900c9194e42080648ca32e8c032464f9a9a01920bbc17700c9) (ReplayFast.packedGroup 6 0x3714234852309e638dc25290030769038602f83d11c42322c13e8e3701c239249058dcf07f2121c27983ed25aa001c70583bd0b3615e430485af1a5a376a1fcc6af1fe2119c006800b198e0efc33b40e184fa38dc645805f01c2001c1fad6e107da1b64758839f08fa002c17443ed890e13cc2ee40e184fa38dc645805f0f5e038424384f325aa382c1de859b0af218242d785111bb50ef655c93970b46376a070cc8b00be46847008c5f0ae203846e78cc70af20e7a1dac5251c8d0e7e2e791f0871f11ec23c867d0a1d0e1e1c38e311bfe390a1c3c0e307a242521b1c341033d0ca61ee88c8864f0c9c71984611c7d0c9e23a80e3211d0c3e2a9848726a10b866ff8cfc8533206c2c48834852f263c08242858af2154c2b2823484d31b3c0cf425b85321562058c6430162162a11ac5db097907c69e88f170e81047601384af06f500160f880050a5e14b4518819f023a0c3c9c18398823b0014297852d1462067c134400583e21e8408e80050d42453c0cf85550d9e28c413580f708e60e24165837715720bc4173828527a100163d082e1046a0a5c12d811d03e20c3c1cc806111860012187c7a10aa90b8614b87a10aaa028a14bc7a104d307c42aa81f284b71e840f8855503e6018c20641f194da096c0f884450aaa29b40f896610aa6176413585a683e31e7c3cd81f084b71704536818c833330ac91340fd81fa0b9c0cc83ec81fb0b9c1e883ec80a303f402841f185260e64051966083570fb41e8819989123eb20bfc0dd0b3e3ee206ec3d1073d00667e983d11be5001604680dd003200cc0188085000a28141f0857f117241cc1948f0e809301240cf417781ee15e4169826b08e6161c5ec804f0a5e0b9a0a2d1df08c608b4232867d129e0a4a098c5790aa63a2207bc25b0bc1028e2d28cc7081901de0d5821d00ed006e00d824f0d961b3409880f70146053c0a28177111e0414152862d070d05de1b1857706f505162cb853f28ea0bf40c492b7076e0f34117843c81ef093c36586cd0d0619f407b814502ee14fc13141778b2e04a455c85790aee4d2c152817f111d0516075940702772ae4094c46f140903de14586d10d9a028c8e6842301d7065407540a38b2e028c6d2813b0252272407b817709b503de09880a30b2e04a46d2813b13921b8cb3d828b0662121426d862d01ee0ce2098c28b0da21b342df837d15720cc413340f7849e155424584a110c20104140828b0092006c36886cd0d060f041db83c3078a5a4c1a581dd105e177c07b859b02620df40f886da8263166ca8193b70a520b140a2830f05cd03de12780490d9a2ae42df83cd0ada2c749b886e3061a0cfc26d4049849e1b2c36686830cfa05740248131051a0a2c140819901ee2ae42bc8577054a07ec44785e905fa5a4c8cc40f78392072c07d829709061554243859b01ee122c447947505fa098c1e296931c3e052c2b1848e81ef120c32186370a6204141738fa71f0a3f9c07b8fc2826301240ae824f0d9a09ac1e6813083f759ec0fd803f039504c601384ff0d961b34341867d111e1764145828d050214fca3a82fd04c6154c0e481cb03325a4c098404982ba006c12786cb0712177c024826d06ee009c55c82e725b2126a024c15d0906093c0ae8555051a0a2c0e580490a8e09a417340498a0213cc1c4881b241600fc41a80492cf6122c1de929884d3177c00d8367222a0a34145916106f505760ae824f0d961b34145828d060a0bfc0e482e102de089c0be84d50c6603a455f8a4f040e1c5c134860e85c30bfc182828d02ba1b34319801b049e1b2c1708abf06f6293c2ea861301d205f4307859d09a906660cc914c85c30bfc3668633049e081a0ccd1172c79057636686330036093c365867d05160a3418282ff0396482c2fa803f0c46121cb3d817d0aee4c9c55c8199044a0ddcaa982070b3e05720ccc6cd007e59ec2bb85850cfa17d4145863300361b442798199088219441e5837906f50666319837b2bce10648754073835e1d2c55f401b80361b34039828d0a5501ce00d86cd064e0b8400d828d243e1b346df86d11c1a1b2c72780730a02001c26b81990502380a0ccc6991fde0acc47988f7221a26a40cc874f268101ce79d804b88020e3a00dc2e10da21b3424480e32072419c025921f1cf20a0480a801b00e200740d98073116e467c7f780070a0217041c7c28b03190b8617086cd08c211d4193c28d1c610b86366908d01c60a3471e424f8f4e1ea427f41bf8a7e0f4a089c00108da15e42438349097a013c43085651f2a19c42bb80410269025e2bc84b104d613042cc91290b71013e146804f0002025c236811282e31c5c56240fd81fa113482540fd88da11541da404f851a025c000846d094e120c07e81b902f6155402782e681fb025c144800108da129c24194f505cd025e1448035045a15e424384bd10c2010407e809704da13cc0b6846922224c1c8e781fb017a00046ff8135038a121c2bc8607090644a40df814b0bbe0b9c0568f7f1fa2398c1598bc9176e2dcc0b88bca826b15e497485b103b503f604b8035222207ec000846d0b7e120c0dc816f05ce2acc6ff8ef10afa3f5204bc22d090e15e401a84690cfa4c1c0fd80bd000211b40c8842f259e08dc8a291290bd64c640dc82ff01d2081c9ba8e8b1d863adc7548ed6800315e4042807f0116))) (q (ReplayFast.packedGroup 6 0x21c013805505ae046408e806f090e196451d841715260b9c5108ab32a3215845418a7321f20c0c530406f823a02a402a82d7107e046432080f70dee154404583990146021c0138aab2692046c51d8ab30baa045c539806f1441047602a86f70aa2022c1cc855308a619645558a3b0237021c0138a210152015416b883f023203dc5498219193a0c1c52740f7958a02a602a854f0645028e02a855101160b6202ac0a30f52021c05180550cf24e5c1a08cc72516009c0d585d3098d01560438ab900aa03dc0438027098e129a02ac0a30682021c05480f7006a01541168553061605142fb87ab0979015605480a30682046c07b80ab00a9046e1b0822c81ef028c6bc85d5010e202c08d80f7049e129a07bc0a901460d0407b411b8152028c1a080bf01ef046c11640bf8a6a419c45c90948153021c05180a9157217541858d7910160e1c08e817e8153028c1a081e1234202a41c3830b06822aac04380270a6e0b9c51d802506f62b1c05f81228153021c05181e1068202a48d082c1101617d405f839d06ea071a05ecf5911723d4a051c0f7010e13fc2a580a3084a2ae41ce81bd051e202c12e40a3810e5adc945808709fe02f41cc80a30f420892051c0a317f103de18580f70492021c23f847b08f25adc9459397001619f41838291038e11a409c929a84bb097413e82f084930a143058087004e121c1bb8248850b0a140438027060e5162142c0bd050a0a342af846104fa39da142c2851cea038c6dc428588ea11846db40f7810e10340f9828d01ed093e185811c817b021c01380bd049e07cc187837709fe14bc124c2e7037710d421c4145804e119c24c82c12a12030e1738a8e817b021c0138307018611ea043c57906e6021a04bc57923d9021e04b8087017a07542cb8365063a020432b803b23d20a1205ec087012e02f40dd87ab028906ee3d585a4817b0bd404b8087234208b48ef8ff123e24d44b308673017a0924a2c829b03760d4c8cc429b9b7a0f447414249acc24d448d081ad037758243cc8144817b021c04b84630cfa1194005847d010e02f404b846322520a9208bc3a3022d05de0d59383094d025e0bb8097010e06ec18587ab090606ac32d85ef17b20b9a0ddc0970f5605dc043800108da129c27d829b02de131a0bbc7a9012f025c04381bb02ee03dc8cb91c505a615e413585c30392090e1d1962682ef021c0dd851d02ee13fa0ddc399037607ca04bc1630272154c2b2858f010e02f42bc809707c613f43da86cd15fe202204bc0870af2056c325809682b7058c338950903c1025e0b181390aa615942c78685010e02f42bc938308fa0ba41cc801102e61acc1a08243252a30ec37d40878aa21694085815b010e072c0e48175012e09241cc9349022d09262a8860a812f0a4c261803f078d021e2a8826b09fe127c043800108da19bc0ba87a7012d06ee236800082b7042c24f85510b4a022c0dd815b0492175437b9129073213ac23542498aa20b6c2d2808b0376070c7ee83a304d615e413685f30216092403182d3072e1544169839e872f0e5cae580ca872f466455583971f96139473341bb821615442d282db05a606ec737830709d90e7e16b82e687370edc219436d90ee2aaa1b2c2d3004d0d1635d86e5246a0d121b1cf17018e16ca1adc38106b508061078211084e54ea01dc03b007e16ca0c0c4f3046905061cc84e905d207840b1812d0c5615942a98579046a133c26884f509ee050403383ff0d6611dc9028519073213a40f092d506820bd448f82c5111e0edc1dd884b19c905060b1862b03c24b5423e91810db21a1431d860d0fca00f40d580eb03020e9c148412d8c561f442b28553025a04e43ec81410af213a41a08e8905960784100823505d30ba41e884891ab50ba664288b918f5080626784d10d1211dc00b41fb8aa604b429941a5840e3b820c6c083158d03861038f6a8153009451d4083944202a45624007800e038c04140078106001c0258475210d020e0038e2d0096118471b404b800e155c00384d500961e941a0839a8097020c00381a500964dbc90f805f024e063440e853f0c6651d407085b301d506960718fba831b2afc9b781fb0096001c041805f040e0634430848b0082038417f828b034a27dc2e58b32831b063417f815883f7001c284404b8096001c1a08048831b038c84e40838106001c145855681db167c55c4083831a391c70b96d1000e155c26a80ed068207ec100842d1666020c7f582731b89080670b96d1000e13542ab80ed068207ec596818d0e96391a041cb2d01d22c041b3842b010507ee00384d50aae03b42798c8b1c5a017c0fd85230ae50636003855726de1352076c401031903861008400800f001c22484ef0d9e03843d3819e81c313fc36787a9033d001e07680e1077a0ed4174836325aa4104243805f08ea429427983ed000e0d949cb8ab90b463d821b2c6c700be166c2bc86090b5e3d841b2834512064aac4c2933b06da3c6490590ba86c70ba407680e1077a017cb5b9197001659ec29184f30b490ba607090770d9e03b41b182e9076903b607083bd076a017c15b907701da0ba623a906c856f331c2bc839f05d20034005847d077e19f42318589056d0ef66c584971ac10ed60708e211c821a9436783b5129e119a1dac4870d9e1a94645805f2d6e465c1aa85790016) (q (ReplayFast.packedGroup 6 0xe2c2e640cd8b461442064c53f26d5027ea3a8feb019a10c404f84a10409030e25f8554812706e402d407f8a7a01fa045c02b0919018e01580630906016c0e485df07060e8c51d8a9314422b1453981d108122ce4049406380b607241c1802b0906018c51d8a211d1e2b1a039d5cd166d018e0158a9280b7022c002c00508da00049454005803e218402080050056015402d848b094215540898ab9004e01cc17381f7151e129c170806305120712039c05500b61554089802700562ae400281270185018e27986090ac603fa02dc00502f6016c015836500aa049c17380c880b705ec55c805507920bc2002c367191a00ac02a830d000a0d9c2e9805b191a039c05c8367191a00ac02a800504224be400f80730e72223a002c36704220edc2e9801f01ba0594091808b000a018a091c367191a00ac02a830c81bb165c040949680e700ac02a830d00c709fc0d6401f803e018c1b38c8c80c7022c09180dd09fe018c9458487097a14fc039812501ba0154093880b094e0e74a1f81c5241619ca092c0dd1572018c9458073024a121c25e853f025d04960928fc2825f00ac02a8104824b1684799412381ba4a2c0158ab909f6030a031c06309fd01fe09381a30c8501ce01584fb05cd007e06e801f00fe022c0158ab909f6015409184bd0c6e14fc3188073157e06bc23d80e907020d6c767886b0a0d048e27f808b00aa091206ec0010cb611b48e9401f811603741ce851301ba0154045801f073a071455c82af094e482c184827704fe1bb40fe8f2081bb2ae403f808b00aa037429f84bd0aa6121c11681230a760dfc25341238c864b8454740dd9572022c26440c9a51606ea063c4870961018e02a8554805700ac55c8055157e009c1d28063018e2a0c51092d9158e032456281e9009d032629683f30cca111c51d841b26c24de2063c02b004e0e942bd82370c2209ec2a9848707de13b2031c0630c2600ac01384f9046e184415e8553090e13b2031c61300560154013806309fe0af429b8a4f013b2afc51092d9158a4efc56340638c2617540158055157e009c4308a3b14424b645628ac70c3e0fac96e8717009f0c14527404980aa0122015c0550056013c16580f9033e16bc0ae404f8056089c0278553004616942b284b309720d1c1e687b50c55013e1d280550216089c34983050056042c04581cb044e013c2f7856b046e21a403185190319018e02a8037018e26ac151404f809e022c0e481690396042c06e857900c6032401b91e90202032a031c2270056013c25983cd138e1bc402a808b039205d408580630a32042c113861109d9018e404914700860a0417f82070b89013e02a810b06da0b4c03183050192010c04e402b8056089c02780fb800211b42bc855300461594109867103721242027c02b011600ac01ec055009d00ae1d2802b007a121c091865a807b00ac3088101026900ae092803d039205d40e582270af2015407d85970caa14641f8836509f602040978441005503ee07d814b007e07842db86330319049601e81cb044e154c0998237031902fe1038ea0807b07240b981cb01f603742bc91d1021600f409b80be807b052c01f803d03c24b54148412389f207240b981cb01ba4b3c02a812502720bfc0914139820213e409ac2270319048e2bc810b03b61db4074820726ea16bc2a28dc681bb17cc1a8826c804759bc01140d5927a43dc047c69d158902161c0863f12e20f9a011c08f10c201040918023027205041d181c500ba2a64042848b09e6162413f94f2810b03540a0812300aa044c94580850aa6176430282ff0eda19d206ac023024656240e6850104d502fe09a83d6816703746f780e31f71023e1d18553097a14fc32d898f0c32021409c810100aa445c945808f27760f0413f82ac811f04141738fd91bfe3f0a042c3a30109007663a801c810b0a3488b402382820a340a081390746071402e816302464a2c2a980d50bee12f42ca87d703f6135c2b881010642015402884a7010a005c04780bf111e0b9cb62842b29820c342a182a7093a008c0ef80030dbe02ca05fc14102720e8c0e2805d03f6058c9458ab9017e0b740c740bf8c22175420e862705d602fa0a0c13906b1048e02a855500aa154c1ae80052b1204e42ec826b074259c406a8035222d046e02d852681531554012c30b0aa20d0401280a90236048c3d583670c9601c425e814103c2096c1c881188283154c1b391a108ca3fc48f8800d06a60c04a4541238aa20d0401280a906ce192c03881b70f4a050406684bd0232154c8ef85f0823700941b3864b0236015450280a90f5612f416185530e8a0e348cc81b31de9046e0c28024815300940c2855100aa0c2c3d5811b051209fc18080f500aa15440128367140a192c25e820f0672164c2a9950907820d2c054411b8aa21eac18580251af21ea40eb83410236048c1388118824715441a0802503ae1ea409183070191046e020811b04b505060128551238a401c2e941239b7631b46ff88b91b6e0adc6da411d81d606aa012c3010049046e15b8548804b0154502802514760c2c11d402594760094563834102f1045e2b282cb028103de1c4853d073645b2054c3b10541028e05182a9010d028e051855103dd028e02a835e810f0154502406f9942305202ac055010e2ae202ac055093e2b1c41f80f70152) (ReplayFast.packedGroup 6 0x3a406780670022002429f87e710160b04210830100ee4a1c5fd95290a721b3417c824d13e23074ab8809102463bea048c6830a7e17e44308105242a19a439f84dd280901de1b382e501d101d6532876d01d202fa033c53f158d008615c8a0480132814004857900e90076012854f09fd00565028367032900461b38a3a80130a242bc813b0022122c01280150a7e13a4502815900110046008828b002a15e41b38293073201b4010845908ae28140cb850d0b1a01dc77f801d01d2019c9c98c95244a266200ec50d0af22ae41b3801d26ea168c6e081b31d1901de2bc8ab90a7e0baa00ec06d0bfa17ec2f685f71dfe44ec68f84150eb6197c4cc8d7f0bb1004614580150af214fc405836b06d2007414983991d6207ac2298a05002213fc3cb8253014602442928e8d0342370a008c293140a17e42fe85ed0bf603c4005801106ce0db403b80eb01233c9c0d08dec80ef17b42ec80c322ad00762bc853f0bda17dc00e8eb10db212b49b5858e803b14fc2bc80251342122c405836b051600541b381e1027613a422c8a05032e00249878105131e4bdc334814307760ff466c93cb061900561458579002a01dc229813a802b0d9c2bc8c2b029e0e0c31a85ed003a2184245829300d6061c942801506c603ac5498a21065228ea00ec07706ce15e4615801d01221abc23380c50a7e04dc14940918af20d9c615853f0bee19ac942806b05260094082898f25ee1f9200ec07706ce15e442c853f0bee0074335928500d60a4c0128abf158e02f417c8a4f15564f6c54940778af20d9c2f685f70b2202440f0401d940a0d9c2bc818906e22ae42c680c90526009400e80eb27a201da064c57906ce30ac3578467018b12b427f40098012086a061c5fd0bf6064a03bc3670a7e04142f68f1703e201dc0d48f1e80130674004409b8c2e174203dc52d131d01be03d806f005901ee015818910160c2c17f876d01c101e65418151147501d615c8ab8809b2a4c10e8a0480970d4419f80eb004200a2023c597139101160e184eb029500c61198260803f054c069400189fe000400f802506ba121c25e80218af204ea000c001064e0e4c03a8021215a11d4722402187a209f471f400180420004018854907a2038c84b40318062096c02083f48063324c1e88d928003008412d8001008a168c55c85790b7e4b4c31086b902da012c018911100164b5497080471c8a383c15a868d0689011e1e890271d0a410c34c82b309c500c602285a30061011672a83d1218100c696a803107a2410c28890be8063394c0668e0e8043008401280010b4203e455c402d80562812010c02504d203e409383cf157100060238f5f004a002427480011eca00841348f5a804311b40008f65008e3d7c00484e9004a049c0264001808e3d7c00484e9117237fc1e88f551eb637844528001137100260238f5f00f201146f084bb1eaa00847b284b51eb61af400488d91dcd00260228de10126281401880091e8601e40238f5f096a3d6c25d8f5500423d9401686bd0d22486c77e899f064245ac073844f00e3172455c4009801228140228de105063d440da8f328013011c7af8079008a378425d8f5500423d940c8809300110116038819700423d940238f5f00e201147ad807b1e8604a4690407b80423d940238f5f00e201140f08a9f1ee23d6c4db80211eca011c7af8071008a0784310857100f2268c8c7812903d901e602380a91ebd00860238f5f004a030c6f080471ebe00942aa8129140a00ac010404d80f63d6a010c0471ebe12e47aa802109663d6c026802504f20a2c14080791e923d447a188b70a161a7c8cf82d1238608e203dcf730b7e03b203ad1972d6e002c31c967a808f14dc27f40459bc20f446f084e9095a047c7aa8f73008a0e242a98f33032e06cc0238e5b1556139c7b4807b116e45ac98a823d1ee1011632d811f1ee61b646f084ad1eaa00842748cf519ee45d42408f490022011435f820904623dc477387b5008e095472d80ef01921822023c4ff021a3d2403691751bc20f4427484ad023e3d547b9804701a23cca023c5ad006e378467a8cf7032213ecae580c524b2026c74a86fb008e154c03a80cb06863dc2086cde107a237842568f55021a04a46f0411f89663d942568f55096a37843f3811f1e920434094c1b31e65047e8ba806d117e12f2004c0091dcd03c637d917881df00948f593f31eda3da43ba849481a312d450281b31bc102f69ba876d034902e601a9562814f15e4333409180d64a1200dc6550b2e120c29f80d100360a340018e890122212c1e685bf0ada0174a8f841081231954241801b051a000c8a4802f85120cc4028401b8caa120c0f085470036067a014c1d50a060b142d983f70ac60a5200bc0291bfe005a014cc8501c635b200bc3d118fd000e0f08ab90512014400180930251000e0f98003093a2ae40538381004a418400b84930d3e1e3447d894d1dd2114200bc27f03c1000e09c81e1093a22e46ff800304fe3ff2001cdff03e6050455c80a703c2009490e832b0052302447c835711a6047c07780f1017a017419a91f9094e000c2a0802f0122005c18680b90aa904e60f08289027201420a0c1e100560a240288a05027306d42534137804a056209ac53f113504be10b8a1a824b00ac0944123858a03aa07fc3b9272d039e117866e81bb)))) (q (q (ReplayFast.packedGroup 6 0x2afc0208ac710d6034405b8063010227b487882f904e5018e5638043015e018a039c9e7116201f2031c011016e2afc020886b00e603144f580630d59031605b804107ba0312039c011008201cc55f40b781a202dc50240d1808203440fa8319140903460088abf237e293a066c011157e08740cd8a2707160762057c011015e010c55f8041158e293c1ed816b21cd031e00480c68197004455f886b019619243b7812107b22952065c011157e21ac51583d9237902be00880410086032456382f9040e02ba064c91f05dd02be0088041157e21ac51d93751db101b60048011008210bc243806e808700241a48183001200440578041085e121c1a484bd111e2814021803102de01b4201820123de0e8c0a540c5802201048738abe80db05bc03640c382c22a1a057c0ab015e2ae205fc3811a8a1d2c4f188ad07cd02ae00483488143004455f946113b222c43bd826480f70874503406f911e12f2020c041152601bc243823680df0044004802b140a2b1c24384b1069212f431e835110c22b1403d8ab9280e28ec1f08ab30262045c0148a2100de078a03dc00906920492027c02b071a00ac8cc8745028e3c6a020c041009e2a4a03cc1e1002e4a0a027cac709f215d400484f9150600ac50280790cce002427c8655144218cc3f3857b158a187c51d840f00562814037877114e625ec3a3864703fe044447688eb156622b445580bd157218e403b845b01420c14055404180822a4c0088009157e00ac05f8a0514762a0c03c958b11d2237448e86ad10c2013c6b883170c46293c51087c3021e4cbc539807b1565029e0538000817f00440d38a210cca2b141f58a8300562814027883f04de042c31281d7157e02fc6008ab2809f00440618abe808301040278a928187218c562404f834e1994027409d80220f2492a404f8012004441f8487096214dc04e804e817f002400880db0132045a056c01102b1026e09881168083026c02080b7015902f600883c9070210fc2d540b78056247c17340ad923e01ba04dc009090e218425e404181160104037d42b1409010651d800900820c5c54940418012004441f8487008213a413684a500de223a020c011149e075441f8abf00822a4c28c806f015a2b1496c8ab307d2026a056c00903621692055c011048d01be1bd806e808b064413a402d805a011200fc21d003d027e04f92f8814700442f24091847e02b2043c043016d01f610c925080ef04b40b14075815606fa033c1d70409016e27c938080ab016c0e1404380aa044a01cc597053900c619d84fa805b04040158038804b121c28a40218042105c2048a9680431fd4517401d85f2293a00ac33d058a00dc0a44011802a2a0c1858a9300aa281402a801d005a0c2c010801102be2b1c08c83df008600940758ab31442354c8bb4011803a0c2c00881191572008402a802501d600b456380870816288451d821f1b2229cc8798313114e293a012c30b1526002402a802d004200942cb85ff158e129443083df140a28ec10e80671566185c4598a73072a43e41fb831514c20b1469780a52a021f0c28b834d0062293a033c21d1b4a0c445394021a80e2ae402180550041010e00480250b0d00b600e8ac4802b0c2c004802500aa281400a8ab90b92161c559401580122a4c2028055140a0d5c1988025002a198c51040158b4a2acc54989dd10c213fa008c0250b75002600a8067001200b41b3853f158e28ec96c81530022218412b807526e900461b38067001200b4008942b07e2579c021407585fe0022033c579157100462bc8ab900120c2c0084043801215e41b3853f05d601ba008cabf00ce01d4431800906ce00ac2bc8043031200442458ac507e6579a03ac3670086053c55f80670d5a28ea008c043029e019c04884ff10c253840084043957e019c004802d008613fc430801102a61ab2021c009005a0d9c23784e919722afc03380090a7e1d2c7968631228a0bec021807d1e550056185800986ce14fc03a8b9d001201dc05183dd002a439a004c075001201541b38b9681470d9c03a8b8680ef00241b380750af2009c59b407580120d9c2bc802705ce01d429f800900aa01dc103815927522794477935280eb01dc1b385790012009c29f81af00aa01d203bc53f158e15e4004802700aa00545498abf00ee24ec22180a305f22cea051ca930012015455f801510d601dc49d925080ef00540048055157e105c1b3863521e6080c031c14f00c501b602d81c8802b00241b3808a8013002400880670a7e00545028a930602298487783250232179c52740098012019c00885791572028c00a804daa322a0a004c067002215e455c80090146462c4f288ef009a4c8450240098022019c004857906ce14fc3f3807700da0df40a7818706360de4210820726ea056412b407780ee053c03380110122028c02694e0814714fc0ac40918a7e4b6203bc57915721f9c03b800906ce14fc9f2876d040e4dd404885a91d9d02461b3853f0eda081c9ba8e9280ef0d9c07482e500ee00242bc836710b20df41b380e9060201dc2bc836710b2033c033801100122ae429f809128d623bc4f280a3017a2cb40aa82c92e063d3a05ec01100ce105c2bc886b13021d2c49040a38af214fc77d8ed90e960b22048c067002215e41b38abf0476171c91182be80ef15e41b3885901ca) (q (ReplayFast.packedGroup 6 0x7c2178487079a15ac00c81a30526078428081072ca20c3438384bd0166028c025831903e9006600480110082001400f842f23c20c32007c01100d611f408a830c800b0044004801f103a01042178487015600140218269004a003c8f1939700d616bc42f813528ea076c1db83c3078a182400c8021260e03fc4d94021873213d427b891f059e047412092e8803300f4ac1400f80120094055801f0086001426f8041085e00648a4800f27060184461803d2c7a217c046935f066200cc01c83530575003e008800f003e02ac0218041085e09a448f839101f900660088043015609a448f8044801f010c00280ab071e004400280ab004a007c021804109be0b340248269005a003c005803f08be00d401c847d012e008408a947503ea0062016c0110156010c00292d504d211a433e938308fa004c0c19307052228141d1802c804b00440558043000a4b84005802508d20be49a640258022010c36a801f0156407c970806b02121c9c02084df085e0b34024884b27ee21441058269004a030417381768093018c8f1806b25c2190a021c00900220014055801f09be012402182fd03ba0f0428b91990bc6002424393072d0a06b428084b0808700240088041003e0014055881d090e0144983806f0166005c149891f0a0213cc2818609035a010a037c051009200140558041085e121c6d5869700de120c060949f07f60cb4048926c80df0024243801f0156001402886971b56012426f80410962140c037809105420ea4502406f801200140558051260e121c2588503003e00d423480670d2e36ac02484df008210bc049941d05ce0be48cc80e90315019e00881d72ac60ddc1d5834f269a027a028c049008210bc00280ab00060784028803d123e129c198940701d50126020801f085e0014055828b123e012400184a703c200f40758feb05f203d2024c0090022010400f80ab000a0a2c063891f103a121c310850109e6140c0d682890166005c304804383ea3fac97c843110be0bb49a6953b08d10016021828b0022002400f80ab008600140d19475026a0f8cb5b804900af2ae4020842f06620624133404380120014055801f090e010c02b84bd0962247c022800308b61404279850300ce217c03794710ace3fdc1e5865080df0024008801f000a010421780ab00862ae402b891f008a000c22e848709621404281806710be1d1c26f8b35059a207403782e703ae3fac2b180cf010a002424384b10a6e01045108a6107020f9c111840712d2281445881cb070610da042c009003e3fac0678487096214dc0209563004617545418a7307020ecc1f3406f815602cc54795090702523c7778fbf051209fc5398333065d019e004891f090e12f4055801f008210bc214842b10a206b4173827f00310116004801f008210bc05d928b0b6a407c21482e70033004455f80450031015e020842f003e02ac00280431572002402184df103a121c258891f00ae4a2c001858309e616240338a9905ce017454740578012121c258881d00ae008c34284790006005c0f340578012121c258806f0006005c02b406f8012121c25880bb0b6a04741e280578b060602021c009002220742bb83d70d6604c4970811710be0f1404c40058012004400f80050ffe02ac0368487097a015c22d815b02ee230c1c8808b022d0016004801f09be02ac002806d103a121c75880032526509425e84b10046212c2798d410b12010c00b406d8022049a002c011015601b4093800480db0044055801f09be010475891e3059a18ac053845b00ad00160088009018e02ac00f881d008210bc24384bd109a212c6a08005123e010c05981e1002e03ac22d809909e6098c48c40438012007c020842f02622ae4001845b0172098c173819906620a2415740058012007c24380c7097a213426f85370fce02ac5768043000a03ec049814f00ba2ae4335855b0ad20be426c80cf010a004455f80458e9e2982021c0090022009c243801f0a6e2074020842f157e02cc0f08017013213cc2b18235157201542ad82e7029e0ce41a780cf14c21d3c042402180ae4e2200fcac700120044020842f090e01bc0088009157e1d2c40d801f03ae010c020842f06920084502806d019e0cfc87e876d08460a7c0ec8a4f041e036c67c804480db00441e4840b10d602fc04e8ab90996148a010c00900220d241e48043157e01046a289e3115a278445586450e961754106837b157202f405f814f019e174a00fcac7003e021c020842f0042010c0368011008210bc55f80af018a03ac05b40c58022010455f808b016f29cc8df8cf9149d02be0088abf008235144f388b1015e004455f8d4513ca23bc0459363237e0072057c42f01d64eac5024087802204ac02040638012199c000401f8022010421780210086018c51f8647010e007c4308296803f004455f804100865094529813f0c8e009c599821d085e0ac41b7801f150e053c55c8b4f02ce029a043c043004e2ccc0ea8a7700120044020821d008610bc0e980dd12762ae487985652412080c543814f25a620143fe8159014e223c40d884f1a32148a031c0110086010455f80631b4a02bc8df8086815f010406480cc810f004455f886b010e0be410380cb07164df4515408780222afc4358849144e0c445214063940a009e0138133010d010e00880af0086) (ReplayFast.packedGroup 6 0xf541b882cf066e3472002c0110012000c27c897b00021874067862506da1d1c32a86330af600ac5028aab157e2fa41f3863f157208a417a81e5012a02a402d84ab05860e348cc8ef51e0e06cc36480591ba211c425f84bb12b2013c78989a52435000e549801100062acc0038a73000a5624386800f158e102c217815900022aac12c8abe800f0044003800f158e102c217815900062acc00280011556002c541800d140a259c6b48a21157204f405485a4801b00440058a83070a0f64003842f001e05645638abf001a109c530822b245900360088009000e002c541842f001e056456393ff05560842005c011000e003c563840b085e05640028001155617542118a050c5e259c51040078022003c5638abf085e28ec00382e70c9228841ee886f14c200045558159058e0072003c011085e003c0ac8ac700062acc0028031140a002c10e8a731cd22d3c0268ab880070044007800300022aac55f8013001a00140188a0502d60be40034013802210bc001800f157e28ec5108ac702b201cc6a2400f8bbe0012003c01100022aac55f85211475000e0048571000a206c1c4800103ae000c29e84d28007001c5028071280e001c502842f000602b45108011157e353c46d88dd21da24f46a280c2800700440008aab157e000c006cac727b6293a003c01100022aac30a8005085e2afc01883ad0baa28845418ac725b205640e781c1099a033c2099401157100165628005140a001c0078553001a004c559400d802200040068e5d00a5004e55c8011157e0004555869d139a186c40a8005140a001c006800115562c240e78a20801f00240088abf00022aac34e89cd0c3620540028a05000e10bc25e800f111e008c000800d1556397455c8a211566073c584400f802200040028a05000e2afc555869d13b222c443885d515060364539400d8b2e02040344007800a28142178483144228ec00882cd002200045558abf01aa01f2002c011158a2afc438800115561a744ec88b1000a05ac3bd8a3b14c24b3400e4005800e2acc0088abf00022aac56288710e2a00141118ad50142437a002c0051b4a2882002ca7300222afc0008aab158a1a744eb88af10e21c541c5800d001e2b1c0028a20801f088c3aa400593b222c403280051fd60b5452784071212298405280de801b00441c58abf00022aac34e89d9116221c41ef840b086d002e1ec821d0621001e008800115562afc0038d4f11ca276404740079442001c563801100022aac55f8ac5029a1a72003c011157e2b144388007075e102451d822114e60ea4ae44007802200045558abf07be21c434e89d9116200140b5843a800b01941108a4f07521a3a001c01107f60b1405a833d006e194c03293291992081c3b6811b04a50006004834900220104217801f000a00040098017018e003455f8a4f000615943158163059601dc00a809305be1a1418f800702ee1c5c17940038022000c007800a802f0044013809b0022000c00596b700350056008809a8027002424384b100120044000845d000a007c40e8041085e121c28084f30a06004c2b186090b6615a400a8bad061900560088041085e007c0028001001a008455f4013802200145278041085e007c000800d157e05c402f400d8012121c32686290a7a003428084f3053100360068157000500360ab801700170044004802903c100060088013000a007c012804100160c64000800d085e0c340e4811500aa090c23e40138022007c012800b1cba010418c8001001a03e40fa80b2801700440008005003e0094527800d01f22afc00581e1052614040838171000d002e00f800b0026041c31440138022002c0008005149e2afc5628717000e473c0be894e801700440008005003e0094527800d01f201042178abf07320c34214811508fa0d54009800b1a96047433081ab008e1414003871700f628f2000c01100320044012803d003e0034020842f085204549c181f90b7e200c0168331260e36ac34b80350bae0234b6e82cd04be000442582f707760a24a54801505410096008800d000a007c020842f090e2afc01280031b561a5c01a85d708d2019c019802f00820014217801f000600d4945808d2dba0a24008825f003e010416680010072212c125949080734f9402b403380220066020842f000a0c32001c00900224a2c00c8002804b00240088005003e01042178025005316d4214830c804b0024020842f003e001400b800d103a0a4c0f080b325f207d42418028801b00240088005003e0104217800d00330f4c008830c802f0044007c075061900360048011008210bc00f800f272e00cc012881d090e0a4c00b81e10a0213cc30493b7020615bc34080b108d200340058019016600ec1738eb501450096004881d090e10c40368024806700440079397003e207401984310072049c0014039801201742438a990c1213cc2584033802201740079397000a007c020842f090e2afc14680031b5600d407b8469011a019c017c31900430b9c143400f80120044002801f008210bc0078021007a0174046951f001a00d40168b1d005e01fc10a402f80220104002801f085e0c341718eb50036129c19f82e6805b0044020801f085e049c401802e804300440048041085e007c002800f103a121c01081270b62009603c8292804300440048041000a))) (q (ReplayFast.packedGroup 2 0x2b145108a3b1566035c541400b800615ec00380050caa18cc27c802b140a200c0798ab923320e343a281471dea17240978b90800f002427c865c800b0024008800512ca257400182d50c4a18740eb84f912f618cc36986550af6107c40e800115562afc562844b014a51641f782fb011209ec3f4953b2bbe) (q (ReplayFast.packedGroup 1 0x1c430852d031a2b140d382510e2a186c51d8a7307ca4b6496e40078012000400180050c7a193c0414005958e002c0018007000a19542bd802b140a) (ReplayFast.packedGroup 0 0x88abf00022aac002883f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40484 : (runProg 6 (evenMask 217) (s40484,get4 s40484 0) p40484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h72 h80 h84 h88 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s40484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3043,Z7525,(R u1 Z3 1)⟩,⟨Z746,(R (R Z4746 u8 8) u72 72),Z746,Z746⟩,⟨Z1552,(R (R Z5650 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u109 Z2323 109),Z6801,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3299,Z7761,Z176⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4845 u8 8) u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5996,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z7015,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4978,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1962,(R Z6318 u80 80),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7207,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3737,Z557,Z557⟩,⟨Z1412,(R (R Z5255 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2161,Z6610,Z2161,Z2161⟩,⟨Z2857,(R Z7407 u80 80),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u93 Z3151 93) 109),Z7544,(R u1 Z39 1)⟩,⟨Z787,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z787,Z787⟩,⟨(R u93 Z1590 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z6843,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3323,Z7794,(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z6082,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2549 113),(R Z7078 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,Z3572,Z485,Z485⟩,⟨Z1307,(R (R Z5039 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z6382,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2763,(R Z7293 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u44 Z574 44),Z3795,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1451,Z5419,Z1451,Z1451⟩,⟨(R u44 Z2198 44),Z6682,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u88 Z2881 88),(R Z7440 u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3216,Z7618,(R u65 Z71 65)⟩,⟨(R u84 Z921 84),(R (R Z4799 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u88 Z1641 88),(R (R Z5786 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2394 45),Z6869,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3372,Z7842,Z293⟩,⟨(R u88 Z1125 88),(R (R Z4899 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1865 u108 108),Z6168,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2586 49),Z7120,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z505,Z3618,Z505,Z505⟩,⟨Z1347,(R (R Z5112 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u39 Z2036 39),Z6448,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2784,Z7318,Z2784,Z2784⟩⟩,⟨⟨(R Z612 u80 80),Z3855,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2240 u108 108),Z6732,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2942,(R Z7459 u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3264,Z7735,(R u65 Z118 65)⟩,⟨(R u84 Z969 84),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1758,(R (R Z5867 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u44 Z2454 44),(R Z6938 u80 80),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z343,Z3455,Z343,Z343⟩,⟨(R u88 Z1177 88),Z4928,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1937,Z6244,Z1937,Z1937⟩,⟨Z2628,Z7169,Z2628,Z2628⟩⟩,⟨⟨Z536,Z3677,Z536,Z536⟩,⟨Z1370,(R (R Z5180 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6552,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2822,Z7383,Z2822,Z2822⟩⟩,⟨⟨Z685,Z3883,Z685,Z685⟩,⟨(R u29 Z1505 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z6778,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2996 u124 124),(R Z7484 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3047 u124 124),Z7529,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z767,(R (R Z4750 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1556 29),Z5666,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z6810,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3306,Z7772,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4849 u8 8) u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7039,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u88 Z1242 88),Z4996,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1968,(R Z6341 u80 80),Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z7243,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z561,Z3756,Z561,Z561⟩,⟨Z1419,(R (R Z5274 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2179,Z6654,Z2179,Z2179⟩,⟨Z2868,(R Z7415 u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3181,Z7557,(R u1 Z43 1)⟩,⟨Z796,(R (R Z4770 u8 8) u72 72),Z796,Z796⟩,⟨(R u93 Z1594 93),Z5736,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2360 109),Z6848,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3331,Z7805,Z256⟩,⟨Z1101,(R (R Z4872 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3582,Z491,Z491⟩,⟨Z1318,Z5047,Z1318,Z1318⟩,⟨(R u39 Z1993 39),Z6396,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2771,(R Z7301 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u44 Z578 44),Z3813,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1468 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z6688,Z2209,Z2209⟩,⟨(R u88 Z2885 88),(R Z7444 u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3237,Z7689,(R u1 Z90 1)⟩,⟨Z926,(R (R Z4803 u8 8) u72 72),Z926,Z926⟩,⟨Z1712,(R (R Z5811 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2398 45),Z6875,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3382,Z7848,(R Z297 u72 72)⟩,⟨(R u88 Z1134 88),(R (R Z4903 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1870 u108 108),Z6192,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2591 49),Z7131,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,Z3633,Z509,Z509⟩,⟨Z1353,(R (R Z5135 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2047,Z6512,Z2047,Z2047⟩,⟨Z2794,Z7331,Z2794,Z2794⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3866,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2246 44),Z6748,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2965,(R Z7464 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3272,Z7740,(R u65 Z128 65)⟩,⟨Z980,(R (R Z4827 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1762 u97 97),Z5874,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2482 u108 108),(R Z6944 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3462,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1182 88),Z4935,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7188 u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z542,Z3688,Z542,Z542⟩,⟨Z1390,(R (R Z5190 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2116 109),Z6568,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z7391,Z2835,Z2835⟩⟩,⟨⟨Z695,Z3889,Z695,Z695⟩,⟨(R u29 Z1509 29),Z5592,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),(R Z6783 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,(R Z7488 u80 80),Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3051,Z7534,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z4755 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),Z6829,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3313 u124 124),Z7782,(R u1 Z195 1)⟩,⟨(R u84 Z1039 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z6024,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z7060,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3534,Z472,Z472⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨Z2743,Z7251,Z2743,Z2743⟩⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5295 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2184 u108 108),Z6668,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2872,(R Z7420 u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3197,Z7588,(R u65 Z63 65)⟩,⟨(R Z803 u8 8),(R (R Z4774 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,(R (R Z5747 u60 60) u124 124),Z1618,Z1618⟩,⟨(R u109 Z2364 109),Z6854,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3339,Z7810,(R Z270 u8 8)⟩,⟨Z1113,(R (R Z4885 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1848,Z6115,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z7087,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3591,Z497,Z497⟩,⟨Z1325,(R (R Z5054 u60 60) u124 124),Z1325,Z1325⟩,⟨(R u39 Z2000 39),Z6416,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2776,(R Z7305 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z582,Z3829,Z582,Z582⟩,⟨(R u29 Z1474 29),Z5455,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,Z6708,Z2231,Z2231⟩,⟨(R u49 Z2902 49),(R Z7450 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3246,Z7699,(R u1 Z100 1)⟩,⟨Z954,(R (R Z4811 u8 8) u72 72),Z954,Z954⟩,⟨(R Z1737 u33 33),(R (R Z5847 u60 60) u124 124),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2420 109),Z6880,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z314,Z3413,Z314,Z314⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6212,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z7148,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z3642,Z518,Z518⟩,⟨Z1357,(R (R Z5154 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2073,Z6524,Z2073,Z2073⟩,⟨Z2802,Z7352,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3875,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2253 44),Z6761,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2982,(R Z7474 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z141,Z3279,Z7745,Z141⟩,⟨(R u84 Z1018 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1789 u33 33),Z5964,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6992,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3471,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨Z1950,Z6284,Z1950,Z1950⟩,⟨(R u84 Z2664 84),(R Z7196 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z546,Z3721,Z546,Z546⟩,⟨Z1396,Z5218,Z1396,Z1396⟩,⟨Z2136,Z6582,Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z7396,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4737 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5606,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),(R Z6788 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3022 u60 60),Z7497,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u45 (R u29 Z3124 29) 45),Z7540,Z35⟩,⟨Z780,(R (R Z4759 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1580 93),Z5704,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6835,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3317,Z7787,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1829 44),Z6052,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2529 49),(R Z7069 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z480,Z3542,Z480,Z480⟩,⟨(R u93 Z1287 93),Z5025,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),Z6368,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2750,Z7278,Z2750,Z2750⟩⟩,⟨⟨Z570,Z3773,Z570,Z570⟩,⟨(R u84 Z1444 84),Z5308,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2188 u108 108),Z6676,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2876 88),(R Z7435 u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3207,Z7603,(R u65 Z67 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4780 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1629,(R (R Z5776 u60 60) u124 124),Z1629,Z1629⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6859,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z283,Z3353,Z7817,Z283⟩,⟨(R Z1119 u24 24),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,Z6132,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7092,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨Z1336,Z5089,Z1336,Z1336⟩,⟨(R u39 Z2031 39),Z6432,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2780,Z7310,Z2780,Z2780⟩⟩,⟨⟨Z593,Z3843,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5462,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2236 u108 108),Z6723,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7455 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3259,Z7711,(R u1 Z104 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4815 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1753,(R (R Z5860 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u44 Z2448 44),Z6903,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u39 Z318 39),Z3430,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1169 u24 24),Z4920,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1928,Z6224,Z1928,Z1928⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z528,Z3649,Z528,Z528⟩,⟨Z1362,Z5164,Z1362,Z1362⟩,⟨(R (R Z2081 u72 72) u103 103),Z6540,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2815,Z7364,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3879,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6770,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z2992,(R Z7478 u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3292,Z7756,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4838 u8 8) u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5988,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2496 49),Z7007,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z429,Z3493,Z429,Z429⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4970,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1956,(R Z6308 u80 80),Z1956,Z1956⟩,⟨(R Z2675 u124 124),Z7202,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z551,Z3730,Z551,Z551⟩,⟨Z1408,(R (R Z5232 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u44 Z2150 44),Z6596,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2845,(R Z7401 u80 80),Z2845,Z2845⟩⟩,⟨⟨Z722,(R (R Z4741 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1533 93),Z5634,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),(R Z6792 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z7516,Z3037,Z3037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3044,Z7526,(R u1 Z5 1)⟩,⟨Z747,(R (R Z4747 u8 8) u72 72),Z747,Z747⟩,⟨Z1553,(R (R Z5651 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6804,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3300,Z7767,(R u84 Z177 84)⟩,⟨(R u84 Z1029 84),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z7024,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3503,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1236 88),Z4979,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1963,(R Z6320 u80 80),Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z7209,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z3738,Z558,Z558⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨Z2170,Z6612,Z2170,Z2170⟩,⟨Z2861,(R Z7409 u80 80),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z7545,(R u1 Z40 1)⟩,⟨Z789,(R (R Z4766 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1591 93),Z5732,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),Z6845,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3324,Z7796,Z244⟩,⟨(R u93 Z1088 93),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z6084,Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R Z7079 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3574,Z486,Z486⟩,⟨Z1309,Z5043,Z1309,Z1309⟩,⟨(R u39 Z1986 39),Z6384,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2768,(R Z7296 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u44 Z575 44),Z3797,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u84 Z1453 84),(R (R Z5428 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2199 44),Z6683,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u88 Z2882 88),(R Z7441 u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨Z87,Z3232,Z7622,Z87⟩,⟨(R u84 Z922 84),(R (R Z4800 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u88 Z1647 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),Z6872,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3373,Z7843,(R Z294 u72 72)⟩,⟨Z1131,(R (R Z4900 u8 8) u72 72),Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z6172,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z506,Z3619,Z506,Z506⟩,⟨Z1349,Z5114,Z1349,Z1349⟩,⟨(R u39 Z2038 39),Z6496,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2785,Z7319,Z2785,Z2785⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3856,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,(R Z6733 u80 80),Z2241,Z2241⟩,⟨Z2946,(R Z7460 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3266,Z7736,(R u65 Z125 65)⟩,⟨(R u84 Z970 84),(R (R Z4824 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1759 u97 97),(R (R Z5869 u60 60) u124 124),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2459,(R Z6940 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R Z347 u72 72),Z3456,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1178 88),Z4931,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1939,Z6252,Z1939,Z1939⟩,⟨(R Z2649 u60 60),Z7170,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z537,Z3680,Z537,Z537⟩,⟨Z1376,(R (R Z5184 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z6556,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2828,Z7386,Z2828,Z2828⟩⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,⟨(R u29 Z1506 29),Z5583,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),(R Z6779 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,(R Z7485 u80 80),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3048 u124 124),Z7530,(R u65 Z19 65)⟩,⟨Z768,(R (R Z4751 u8 8) u72 72),Z768,Z768⟩,⟨(R u29 Z1557 29),Z5668,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6813,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z187 84),Z3310,Z7773,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4850 u8 8) u72 72),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨Z2522,Z7049,Z2522,Z2522⟩⟩,⟨⟨Z465,Z3527,Z465,Z465⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4999 u60 60) u124 124),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1969,(R Z6343 u80 80),Z1969,Z1969⟩,⟨Z2731,Z7245,Z2731,Z2731⟩⟩,⟨⟨Z562,Z3758,Z562,Z562⟩,⟨Z1425,Z5281,Z1425,Z1425⟩,⟨Z2180,Z6656,Z2180,Z2180⟩,⟨Z2869,(R Z7417 u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3182,Z7559,(R u1 Z44 1)⟩,⟨(R Z798 u8 8),(R (R Z4771 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1595 93),Z5738,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2361 109),Z6850,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3333,Z7806,Z267⟩,⟨Z1102,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z1102,Z1102⟩,⟨(R u44 Z1838 44),(R Z6110 u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2554 113),Z7084,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z492,Z3585,Z492,Z492⟩,⟨Z1321,(R (R Z5048 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z6400,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2772,(R Z7302 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,⟨(R u29 Z1469 29),Z5441,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,Z6692,Z2215,Z2215⟩,⟨(R u88 Z2886 88),(R Z7445 u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3242,Z7691,(R u1 Z91 1)⟩,⟨Z927,(R (R Z4804 u8 8) u72 72),Z927,Z927⟩,⟨Z1723,(R (R Z5814 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u109 Z2409 109),Z6876,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3385,Z7851,Z298⟩,⟨(R u88 Z1135 88),Z4904,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1871,Z6196,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7133,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z3637,Z510,Z510⟩,⟨Z1354,Z5136,Z1354,Z1354⟩,⟨Z2067,Z6514,Z2067,Z2067⟩,⟨(R u39 Z2795 39),Z7344,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3868,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2247 44),(R Z6749 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z2970 u60 60),(R Z7465 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3273,Z7742,(R u65 Z129 65)⟩,⟨(R Z988 u81 81),(R (R Z4829 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1763 u97 97),Z5935,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6945 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3463,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1183 88),Z4936,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1946,Z6274,Z1946,Z1946⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7191 u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z543,Z3707,Z543,Z543⟩,⟨Z1393,(R (R Z5191 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u109 Z2121 109),Z6572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z7393,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z696,(R (R Z4733 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1510 29),Z5593,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2312 45),(R Z6784 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z7490,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3105,Z7536,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z4756 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6830,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3314,Z7783,(R u1 Z200 1)⟩,⟨Z1042,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z1042,Z1042⟩,⟨(R u44 Z1826 44),Z6026,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2526 49),Z7064,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3536,Z475,Z475⟩,⟨(R u29 Z1266 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z6360,Z1974,Z1974⟩,⟨Z2744,Z7254,Z2744,Z2744⟩⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,⟨Z1440,(R (R Z5300 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2185 u108 108),Z6670,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2873 88),(R Z7421 u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3199,Z7589,(R u65 Z64 65)⟩,⟨Z883,(R (R Z4775 u8 8) u72 72),Z883,Z883⟩,⟨Z1625,Z5748,Z1625,Z1625⟩,⟨(R u109 Z2365 109),Z6855,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z272,Z3341,Z7811,Z272⟩,⟨Z1114,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z1114,Z1114⟩,⟨Z1850,Z6116,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3593,Z498,Z498⟩,⟨Z1327,(R (R Z5055 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z6420,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2777,(R Z7306 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u44 Z583 44),Z3830,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1477 29),Z5457,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2232,Z6712,Z2232,Z2232⟩,⟨Z2916,(R Z7451 u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3254,Z7703,(R u1 Z101 1)⟩,⟨Z955,(R (R Z4812 u8 8) u72 72),Z955,Z955⟩,⟨Z1749,Z5849,Z1749,Z1749⟩,⟨(R u109 Z2421 109),Z6882,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u39 Z315 39),Z3417,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1160,Z4915,Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z6214,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z7149,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z3644,Z519,Z519⟩,⟨Z1358,Z5158,Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),Z6528,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2803 39),Z7353,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3876,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2255 44),(R Z6764 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z2989,(R Z7475 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3280,Z7746,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1799,Z5968,Z1799,Z1799⟩,⟨(R (R Z2487 u80 80) u108 108),Z6995,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z3488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1190,Z4962,Z1190,Z1190⟩,⟨Z1951,Z6288,Z1951,Z1951⟩,⟨(R u84 Z2667 84),(R Z7197 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z547,Z3725,Z547,Z547⟩,⟨Z1402,(R (R Z5219 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u44 Z2138 44),Z6584,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2840,Z7397,Z2840,Z2840⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4738 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),Z5610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),(R Z6789 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z7512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3141 93) 109),Z7541,(R u1 Z36 1)⟩,⟨Z781,(R (R Z4761 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1581 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),Z6839,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3318,Z7789,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z6060,Z1830,Z1830⟩,⟨(R u49 Z2530 49),(R Z7071 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z481,Z3543,Z481,Z481⟩,⟨(R u93 Z1292 93),(R (R Z5026 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1980 39),Z6370,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2754,Z7280,Z2754,Z2754⟩⟩,⟨⟨Z571,Z3774,Z571,Z571⟩,⟨Z1445,(R (R Z5310 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2189,Z6678,Z2189,Z2189⟩,⟨Z2877,(R Z7436 u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3208,Z7609,(R u65 Z68 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1630 u24 24),(R (R Z5780 u60 60) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u45 Z2385 45),Z6860,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z290,Z3355,Z7834,Z290⟩,⟨Z1120,(R (R Z4894 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R u49 Z2577 49),Z7093,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z502,Z3614,Z502,Z502⟩,⟨Z1341,(R (R Z5099 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z6436,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2781,Z7311,Z2781,Z2781⟩⟩,⟨⟨Z594,Z3847,Z594,Z594⟩,⟨(R u93 Z1486 93),Z5464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2237 u108 108),Z6725,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2933 113),(R Z7456 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3260,Z7723,(R u65 Z115 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4817 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1755,(R (R Z5861 u60 60) u124 124),Z1755,Z1755⟩,⟨Z2449,Z6931,Z2449,Z2449⟩⟩,⟨⟨(R u39 Z320 39),Z3451,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1171 u24 24),Z4922,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1931,Z6228,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z7166,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3651,Z531,Z531⟩,⟨Z1365,(R (R Z5175 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2083,Z6546,Z2083,Z2083⟩,⟨Z2817,Z7369,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3880,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5557,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6774,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z2993 u124 124),(R Z7480 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3293,Z7757,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1023 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5990,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7010,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3495,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1229 88),Z4973,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,(R Z6312 u80 80),Z1957,Z1957⟩,⟨Z2681,Z7204,Z2681,Z2681⟩⟩,⟨⟨Z554,Z3732,Z554,Z554⟩,⟨Z1409,Z5233,Z1409,Z1409⟩,⟨(R u44 Z2151 44),Z6600,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2846,(R Z7402 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4742 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1534 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),Z6796,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z7520,Z3038,Z3038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3045,Z7527,(R u1 Z9 1)⟩,⟨Z748,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z748,Z748⟩,⟨(R u29 Z1554 29),Z5656,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6808,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3304,Z7770,(R u84 Z181 84)⟩,⟨(R u84 Z1030 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z7026,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3505,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4981,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1966,(R Z6328 u80 80),Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z7213,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z3739,Z559,Z559⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨Z2171,Z6624,Z2171,Z2171⟩,⟨(R Z2864 u24 24),(R Z7410 u80 80),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3174,Z7553,(R u1 Z41 1)⟩,⟨Z790,(R (R Z4767 u8 8) u72 72),Z790,Z790⟩,⟨(R u93 Z1592 93),Z5733,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z6846,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3325,Z7803,Z247⟩,⟨(R Z1091 u81 81),(R (R Z4869 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1835 44),Z6092,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2551 113),(R Z7080 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z3575,Z488,Z488⟩,⟨Z1316,(R (R Z5044 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u39 Z1987 39),Z6388,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,(R Z7298 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z576,Z3799,Z576,Z576⟩,⟨(R u84 Z1456 84),Z5430,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2203,Z6684,Z2203,Z2203⟩,⟨Z2883,(R Z7442 u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z88,Z3234,Z7625,Z88⟩,⟨(R u84 Z923 84),(R (R Z4801 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u88 Z1650 88),(R (R Z5799 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6873,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3375,Z7844,(R Z295 u72 72)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1868 u108 108),Z6180,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2589 49),Z7128,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨Z1351,(R (R Z5124 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2042,Z6500,Z2042,Z2042⟩,⟨Z2786,Z7323,Z2786,Z2786⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3857,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2243 44),Z6743,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2953,(R Z7462 u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3267,Z7738,(R u65 Z126 65)⟩,⟨(R u84 Z971 84),(R (R Z4825 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1760 u97 97),(R (R Z5870 u60 60) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2469,(R Z6942 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3458,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1180 88),Z4933,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1940,Z6256,Z1940,Z1940⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7173 u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z539,Z3682,Z539,Z539⟩,⟨Z1380,(R (R Z5187 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z6560,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z7387,Z2831,Z2831⟩⟩,⟨⟨Z688,Z3885,Z688,Z688⟩,⟨(R u29 Z1507 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2300 45),(R Z6780 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u124 124),(R Z7486 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3049 u124 124),Z7531,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z4753 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6816,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3311 u124 124),Z7774,(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4852 u8 8) u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u44 Z1823 44),Z6016,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2523 49),(R Z7053 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z466,Z3528,Z466,Z466⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5005,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1971,(R Z6346 u80 80),Z1971,Z1971⟩,⟨Z2734,Z7248,Z2734,Z2734⟩⟩,⟨⟨Z563,Z3759,Z563,Z563⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5282 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2182,Z6660,Z2182,Z2182⟩,⟨(R u88 Z2870 88),(R Z7418 u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3183,Z7566,(R u1 Z45 1)⟩,⟨(R Z799 u8 8),(R (R Z4772 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1604,(R (R Z5740 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2362 109),Z6851,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3335,Z7807,(R Z268 u8 8)⟩,⟨Z1105,(R (R Z4874 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1845,Z6113,Z1845,Z1845⟩,⟨(R u113 Z2555 113),Z7085,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z495,Z3586,Z495,Z495⟩,⟨Z1322,(R (R Z5051 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z6408,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2774,(R Z7303 u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u44 Z580 44),Z3826,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1470 29),Z5450,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z6696,Z2229,Z2229⟩,⟨Z2893,(R Z7447 u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3244,Z7696,(R u1 Z92 1)⟩,⟨(R Z934 u81 81),(R (R Z4809 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),(R (R Z5815 u60 60) u124 124),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2411 109),Z6877,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3405,Z7852,(R Z299 u72 72)⟩,⟨(R u88 Z1137 88),Z4907,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6200,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z7139,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,Z3639,Z511,Z511⟩,⟨Z1355,(R (R Z5145 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2068,Z6516,Z2068,Z2068⟩,⟨Z2796,Z7345,Z2796,Z2796⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u93 Z1495 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2249 44),Z6753,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2978,(R Z7466 u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3274,Z7743,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4831 u8 8) u72 72),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R (R Z2484 u80 80) u108 108),Z6949,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z352 u103 103),Z3464,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1184 88),Z4952,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1947,Z6276,Z1947,Z1947⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7192 u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z544,Z3710,Z544,Z544⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z6578,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z7394,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z714,(R (R Z4734 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1527 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),(R Z6785 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u60 60),Z7492,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3115 29) 45),Z7537,(R u65 Z28 65)⟩,⟨Z776,(R (R Z4757 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z6831,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3315 u124 124),Z7785,(R u1 Z201 1)⟩,⟨(R u29 Z1044 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1827 44),Z6028,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2527 49),Z7067,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z476,Z3538,Z476,Z476⟩,⟨(R u93 Z1281 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨Z2748,Z7259,Z2748,Z2748⟩⟩,⟨⟨Z568,Z3765,Z568,Z568⟩,⟨(R u84 Z1441 84),(R (R Z5304 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2186 u108 108),Z6672,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2874,(R Z7422 u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3205,Z7596,(R u65 Z65 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4777 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1627 u24 24),(R (R Z5750 u60 60) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2382,Z6857,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3351,Z7814,Z281⟩,⟨(R Z1116 u24 24),(R (R Z4887 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,Z6120,Z1851,Z1851⟩,⟨Z2574,Z7090,Z2574,Z2574⟩⟩,⟨⟨Z499,Z3595,Z499,Z499⟩,⟨Z1330,Z5062,Z1330,Z1330⟩,⟨(R u39 Z2002 39),Z6428,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2778,Z7307,Z2778,Z2778⟩⟩,⟨⟨(R u44 Z584 44),Z3837,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1483 29),Z5460,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2233,Z6721,Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R Z7452 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3255,Z7709,(R u1 Z102 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4813 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1751,(R (R Z5851 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u109 Z2424 109),Z6883,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u39 Z316 39),Z3422,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1165,Z4917,Z1165,Z1165⟩,⟨(R (R Z1920 u97 97) u103 103),Z6216,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7151,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z3645,Z522,Z522⟩,⟨Z1359,(R (R Z5162 u60 60) u124 124),Z1359,Z1359⟩,⟨(R (R Z2079 u72 72) u103 103),Z6532,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2804 39),Z7361,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3877,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5547,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2257 44),Z6766,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z2990,(R Z7476 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3284,Z7747,(R Z163 u8 8)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4836 u8 8) u72 72),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1800,Z5976,Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z7001,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3489,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,(R (R Z4963 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1953,Z6290,Z1953,Z1953⟩,⟨(R u84 Z2670 84),(R Z7199 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z548,Z3726,Z548,Z548⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨(R u44 Z2140 44),Z6588,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2841,(R Z7398 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4739 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),(R Z6790 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3024 u60 60),Z7513,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3147 93) 109),Z7542,(R u1 Z37 1)⟩,⟨Z783,(R (R Z4763 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1582 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),Z6840,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3319,Z7790,(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R Z7072 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3564,Z482,Z482⟩,⟨(R u93 Z1293 93),Z5027,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1982 39),Z6372,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2757,Z7285,Z2757,Z2757⟩⟩,⟨⟨(R u44 Z572 44),Z3793,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u84 Z1447 84),(R (R Z5311 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2191 44),Z6680,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u88 Z2879 88),(R Z7438 u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3209,Z7610,(R u65 Z69 65)⟩,⟨(R Z908 u17 17),(R (R Z4782 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1631 u24 24),(R (R Z5783 u60 60) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u45 Z2386 45),Z6861,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z291,Z3357,Z7835,Z291⟩,⟨(R u88 Z1122 88),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z7094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z503,Z3615,Z503,Z503⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨(R u39 Z2033 39),Z6440,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2782,Z7312,Z2782,Z2782⟩⟩,⟨⟨Z599,Z3850,Z599,Z599⟩,⟨(R u93 Z1487 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2238 u108 108),Z6728,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7457 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3261,Z7725,(R u65 Z116 65)⟩,⟨(R u84 Z967 84),(R (R Z4819 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1756,(R (R Z5863 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u44 Z2452 44),(R Z6932 u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z321 u8 8),Z3452,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1172 u24 24),Z4925,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1934,Z6232,Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z7167,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z3672,Z533,Z533⟩,⟨Z1368,Z5176,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6548,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z7375,Z2818,Z2818⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨(R u29 Z1503 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6775,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z2994 u124 124),(R Z7481 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3294,Z7758,(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4840 u8 8) u72 72),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5992,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2506 113),Z7011,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1231 88),(R (R Z4976 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1960,(R Z6314 u80 80),Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7205,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z3733,Z555,Z555⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨(R u44 Z2152 44),Z6606,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2851,(R Z7403 u80 80),Z2851,Z2851⟩⟩,⟨⟨Z729,(R (R Z4744 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1535 93),Z5637,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z6797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7522,Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3046 u124 124),Z7528,(R u1 Z12 1)⟩,⟨Z750,(R (R Z4749 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1555 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3305,Z7771,Z182⟩,⟨(R u84 Z1031 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1820 44),Z6008,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2515 113),Z7029,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3506,Z455,Z455⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4988 u60 60) u124 124),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1967,(R Z6330 u80 80),Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7224,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z560,Z3741,Z560,Z560⟩,⟨Z1416,(R (R Z5265 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2172,Z6628,Z2172,Z2172⟩,⟨Z2867,(R Z7413 u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3180,Z7556,(R u1 Z42 1)⟩,⟨Z793,(R (R Z4769 u8 8) u72 72),Z793,Z793⟩,⟨(R u93 Z1593 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2359 109),Z6847,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3328,Z7804,Z255⟩,⟨Z1095,(R (R Z4871 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u44 Z1836 44),Z6100,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2552 113),(R Z7081 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,Z3581,Z489,Z489⟩,⟨Z1317,Z5045,Z1317,Z1317⟩,⟨(R u39 Z1989 39),Z6392,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2770,(R Z7299 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z577,Z3800,Z577,Z577⟩,⟨(R Z1462 u124 124),Z5432,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2205,Z6686,Z2205,Z2205⟩,⟨(R u88 Z2884 88),(R Z7443 u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3235,Z7688,(R u1 Z89 1)⟩,⟨(R u84 Z924 84),(R (R Z4802 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1655 u80 80),Z5800,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6874,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3376,Z7846,(R Z296 u72 72)⟩,⟨(R u88 Z1133 88),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1869 u108 108),Z6184,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2590 49),Z7129,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z508,Z3632,Z508,Z508⟩,⟨Z1352,Z5129,Z1352,Z1352⟩,⟨Z2044,Z6504,Z2044,Z2044⟩,⟨Z2787,Z7324,Z2787,Z2787⟩⟩,⟨⟨(R Z615 u108 108),Z3861,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2244 44),Z6744,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2964,(R Z7463 u80 80),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3268,Z7739,(R u65 Z127 65)⟩,⟨Z979,(R (R Z4826 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1761 u97 97),(R (R Z5872 u60 60) u124 124),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2475,(R Z6943 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3460,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1181 88),(R (R Z4934 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z6260,Z1943,Z1943⟩,⟨(R Z2651 u20 20),Z7187,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z541,Z3684,Z541,Z541⟩,⟨Z1383,Z5188,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6564,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),Z7390,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z694,Z3886,Z694,Z694⟩,⟨(R u29 Z1508 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),(R Z6782 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,(R Z7487 u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3050 u124 124),Z7533,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z4754 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),Z5670,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6817,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,(R Z3312 u124 124),Z7775,Z194⟩,⟨(R u84 Z1035 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z7054,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3531,Z471,Z471⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z1972,(R Z6348 u80 80),Z1972,Z1972⟩,⟨Z2736,Z7249,Z2736,Z2736⟩⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,⟨(R (R Z1438 u20 20) u60 60),Z5283,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2183 u108 108),Z6664,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2871,(R Z7419 u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3195,Z7580,(R u65 Z62 65)⟩,⟨(R Z802 u8 8),(R (R Z4773 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R (R Z5744 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6853,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3337,Z7809,(R Z269 u8 8)⟩,⟨Z1112,(R (R Z4875 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨Z1323,Z5052,Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z6412,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2775,(R Z7304 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u44 Z581 44),Z3827,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1473 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z6700,Z2230,Z2230⟩,⟨(R u49 Z2895 49),(R Z7449 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3245,Z7697,(R u1 Z99 1)⟩,⟨Z953,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z953,Z953⟩,⟨(R Z1736 u33 33),(R (R Z5840 u60 60) u124 124),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2412 109),Z6879,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3410,Z300,Z300⟩,⟨Z1146,Z4910,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6204,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z7141,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨Z1356,Z5146,Z1356,Z1356⟩,⟨Z2070,Z6520,Z2070,Z2070⟩,⟨(R u39 Z2797 39),Z7351,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3874,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2251 44),Z6759,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2979,(R Z7467 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z139,Z3278,Z7744,Z139⟩,⟨(R u84 Z1017 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z1770 39),Z5960,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2485 u80 80),Z6951,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z406,Z3465,Z406,Z406⟩,⟨Z1186,Z4957,Z1186,Z1186⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨Z2660,(R Z7193 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z545,Z3719,Z545,Z545⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R Z2133 u97 97),Z6580,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2838 u103 103),Z7395,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z715,(R (R Z4736 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1528 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),(R Z6787 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3021 u60 60),Z7493,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u45 (R u29 Z3121 29) 45),Z7538,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z778,(R (R Z4758 u8 8) u72 72),Z778,Z778⟩,⟨(R u29 Z1569 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),Z6834,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3316 u124 124),Z7786,(R u65 Z221 65)⟩,⟨(R Z1065 u17 17),(R (R Z4858 u8 8) u72 72),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1828,Z6036,Z1828,Z1828⟩,⟨(R u49 Z2528 49),(R Z7068 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3540,Z478,Z478⟩,⟨(R u93 Z1286 93),Z5023,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6366,Z1976,Z1976⟩,⟨Z2749,Z7266,Z2749,Z2749⟩⟩,⟨⟨(R u44 Z569 44),Z3767,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1442,(R (R Z5307 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2187,Z6674,Z2187,Z2187⟩,⟨(R u88 Z2875 88),(R Z7434 u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3206,Z7597,(R u65 Z66 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z4779 u8 8) u72 72),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1628 u24 24),(R (R Z5751 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2383 45),Z6858,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3352,Z7816,Z282⟩,⟨(R Z1117 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z6128,Z1854,Z1854⟩,⟨Z2575,Z7091,Z2575,Z2575⟩⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨Z1335,(R (R Z5070 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z2779,Z7309,Z2779,Z2779⟩⟩,⟨⟨(R u44 Z585 44),Z3841,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1484 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z6722,Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R Z7453 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3258,Z7710,(R u1 Z103 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4814 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1752,(R (R Z5857 u60 60) u124 124),Z1752,Z1752⟩,⟨Z2435,Z6887,Z2435,Z2435⟩⟩,⟨⟨Z317,Z3427,Z317,Z317⟩,⟨Z1167,(R (R Z4918 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1924,Z6220,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z7159,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z524,Z3647,Z524,Z524⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨(R (R Z2080 u72 72) u103 103),Z6536,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2807 39),Z7362,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3878,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5550,Z1500,Z1500⟩,⟨(R u44 Z2260 44),Z6769,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z2991,(R Z7477 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z3285 u60 60),Z7754,(R (R Z164 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4837 u8 8) u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1811,Z5980,Z1811,Z1811⟩,⟨(R u49 Z2492 49),Z7003,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3491,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1200,Z4964,Z1200,Z1200⟩,⟨Z1954,Z6292,Z1954,Z1954⟩,⟨(R u84 Z2673 84),(R Z7200 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z550,Z3729,Z550,Z550⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨(R u44 Z2147 44),Z6592,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2843,(R Z7400 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4740 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),(R Z6791 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3025,Z7514,Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3150 93) 109),Z7543,(R u1 Z38 1)⟩,⟨Z784,(R (R Z4764 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1583 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2339 45),Z6842,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3320,Z7793,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),Z6080,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2532 49),(R Z7074 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3566,Z483,Z483⟩,⟨(R Z1304 u81 81),Z5036,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1983 39),Z6380,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2762,Z7286,Z2762,Z2762⟩⟩,⟨⟨Z573,Z3794,Z573,Z573⟩,⟨(R u84 Z1450 84),Z5418,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2197 44),Z6681,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2880,(R Z7439 u80 80),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3211,Z7611,(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R (R Z4783 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1632 u24 24),Z5785,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6862,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z292,Z3359,Z7841,Z292⟩,⟨(R u88 Z1124 88),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1863,Z6150,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z7103,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z504,Z3617,Z504,Z504⟩,⟨Z1345,Z5106,Z1345,Z1345⟩,⟨(R u39 Z2035 39),Z6444,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2783,Z7314,Z2783,Z2783⟩⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨(R u93 Z1488 93),Z5471,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2239 u108 108),Z6729,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7458 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3263,Z7733,(R u65 Z117 65)⟩,⟨(R u84 Z968 84),(R (R Z4822 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1757,(R (R Z5866 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u44 Z2453 44),(R Z6937 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z340,Z3454,Z340,Z340⟩,⟨(R Z1173 u24 24),Z4926,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,Z6240,Z1936,Z1936⟩,⟨Z2626,Z7168,Z2626,Z2626⟩⟩,⟨⟨Z534,Z3675,Z534,Z534⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z6550,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2820,Z7376,Z2820,Z2820⟩⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,⟨(R u29 Z1504 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6777,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z2995 u124 124),(R Z7483 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3298,Z7760,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4842 u8 8) u72 72),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1815 u97 97),Z5994,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2507 113),Z7012,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3498,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4977,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1961,(R Z6316 u80 80),Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7206,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z3735,Z556,Z556⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨Z2852,(R Z7405 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z745,(R (R Z4745 u8 8) u72 72),Z745,Z745⟩,⟨(R u93 Z1536 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z6798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z7523,Z3042,Z3042⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40484 ok40484)
