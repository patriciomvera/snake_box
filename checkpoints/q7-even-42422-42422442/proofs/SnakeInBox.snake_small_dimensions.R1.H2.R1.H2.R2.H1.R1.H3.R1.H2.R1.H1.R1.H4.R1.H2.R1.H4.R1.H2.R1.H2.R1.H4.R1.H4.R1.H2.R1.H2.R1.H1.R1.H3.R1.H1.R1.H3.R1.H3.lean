import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715326490739862650896) (lf 57349) (lf 57349)) (node (lf 237595) (lf 10403037198) (lf 237595) (lf 237595)) (node (lf 11953940565911115726917) (lf 96766553096206) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16577781927)) (node (node (lf 110511187370117) (lf 7379481341585722294300) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046733833) (lf 1130531059885998102) (lf 7046733833) (lf 7046733833)) (node (lf 119311039013001) (lf 114362497499206) (lf 119311039013001) (lf 119311039013001)) (lf 1675403390463279188)) (node (node (lf 783705509597364358) (lf 117659287601196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 891809493645049904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 134704470204565) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 1736788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 1130534362850115672) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3277145))) (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (node (lf 157232243359758) (lf 1044920335231418382) (lf 157232243359758) (lf 157232243359758)) (node (lf 1468220762355195910) (lf 108861583835156) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1941613)) (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 13154607172) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 135255768875116) (lf 59928820162629) (lf 59928820162629)) (lf 16577880279)) (node (node (lf 10035389090457605750792) (lf 7896125293534955274286) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 891813891691561016) (lf 1466419) (lf 1466419)) (lf 119311441748119) (lf 3359007)) (node (node (lf 118207768879251) (lf 792718755695558664) (lf 118207768879251) (lf 118207768879251)) (node (lf 466997) (lf 7969633025762309292040) (lf 466997) (lf 466997)) (lf 843877) (lf 3178857))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 1130504671472320532) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 101166076067876) (lf 48933703852103) (lf 48933703852103)) (lf 1648378493627318318)) (node (node (lf 95117487743109) (lf 100066161770526) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 792723704772952100) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 9076689887159191650340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007257)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1130517868833275972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973401625) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 1130537656016338952) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 6125057697579801018376) (lf 1564843) (lf 1564843)) (lf 7852630117) (lf 3195253))) (node (node (node (lf 13355786375) (lf 7822338305145354944536) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 16845553686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 107763951239216) (lf 114912455614661) (lf 114912455614661)) (lf 1941713)) (node (node (lf 17043571204107) (lf 98967589650476) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524510375) (lf 1130512369261789222) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 9076843038133824847960) (lf 16309215443) (lf 16309215443)) (lf 3195139)) (node (node (lf 86321931657363) (lf 112163608428616) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 1130531063107223622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1558296054108602394) (lf 3342661)) (node (node (lf 10330573028832560988168) (lf 1130511268005314572) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094009373) (lf 7969930263337716285448) (lf 4094009373) (lf 4094009373)) (lf 7986815079) (lf 3539327)))) (node (node (node (node (lf 1161938600137375748) (lf 6641602564839673528336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269907) (lf 792718756098211854) (lf 1269907) (lf 1269907)) (node (lf 11953940565911115702276) (lf 127552879132686) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1621353597059760200)) (node (node (lf 900799099506311300) (lf 7822230220953321111580) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897673) (lf 1130537656955863062) (lf 7046897673) (lf 7046897673)) (node (lf 7969930299079227113608) (lf 130855172161606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662517)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 972874286937866288) (lf 3288719405) (lf 3288719405)) (lf 9002984002601856041108) (lf 3162383)) (node (node (lf 1237015) (lf 1130480481410842632) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1130533264412213352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820701) (lf 3318163))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 1130534357884059662) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023060679) (lf 90170020102166) (lf 127008023060679) (lf 127008023060679)) (lf 1639370194458083372)) (node (node (lf 42333143965709) (lf 7896161312436369653788) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 16846028880) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 6789149506826970382372) (lf 114912724082885) (lf 114912724082885)) (lf 16577650871)) (node (node (lf 114908697059465) (lf 1425454) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 972878684984377400) (lf 12282405043) (lf 12282405043)) (lf 122609976533143) (lf 3490079)) (node (node (lf 100615582834823) (lf 882790748243132424) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 91268592222216) (lf 101717107974297) (lf 101717107974297)) (lf 942187) (lf 3178861))) (node (node (node (lf 1006706695) (lf 7822203197156533583896) (lf 1006706695) (lf 1006706695)) (node (lf 125356406513796) (lf 1130512368053829652) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933166964745) (lf 118758262374436) (lf 48933166964745) (lf 48933166964745)) (lf 16040960233)) (node (node (lf 112711552868493) (lf 112160789856286) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 972867689868099620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 7969786164642314584102) (lf 5436416017) (lf 5436416017)) (lf 16443449529)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1130531062973005892) (lf 134702322573477) (lf 134702322573477)) (lf 12691760790363645214744) (lf 3350935)) (node (node (lf 1253401) (lf 1130481581190922252) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 8560027915313891016712) (lf 1466523) (lf 1466523)) (lf 6778560549) (lf 3211639))) (node (node (node (lf 11208417415) (lf 1245208) (lf 11208417415) (lf 11208417415)) (node (lf 7046750245) (lf 792718756635082774) (lf 7046750245) (lf 7046750245)) (node (lf 119311039013063) (lf 127555160834096) (lf 119311039013063) (lf 119311039013063)) (lf 1908913)) (node (node (lf 25840603750407) (lf 100067101294636) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221927) (lf 1044926383417786406) (lf 131403519221927) (lf 131403519221927)) (lf 64327403610181) (lf 3285391)) (node (node (lf 117108525670547) (lf 117661166649416) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 1130537660177088582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056413) (lf 3260743)) (node (node (lf 101715094462601) (lf 1130522263121756172) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 6051171644292049518604) (lf 12819292335) (lf 12819292335)) (lf 7449927751) (lf 6715299469142098378768)))) (node (node (node (node (lf 1138823) (lf 7527055287578597376016) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 882790748645785614) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 7305649321597894688782) (lf 117111478853765) (lf 117111478853765)) (lf 1908965)) (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 11007123492) (lf 7181017131) (lf 7181017131)) (node (lf 8560262142083443753096) (lf 127557308317776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443416757)) (node (node (lf 26939175854089) (lf 100067235512366) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 1130533260654116912) (lf 3288719377) (lf 3288719377)) (lf 65426915254355) (lf 3277077)) (node (node (lf 47830836387863) (lf 1130484879457419272) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 1108013062084804712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3490145))) (node (node (node (lf 9463472261) (lf 117657408552976) (lf 9463472261) (lf 9463472261)) (node (lf 3557138469) (lf 698140415546802196) (lf 3557138469) (lf 3557138469)) (node (lf 126457260597382) (lf 127553416003606) (lf 126457260597382) (lf 126457260597382)) (lf 15906676941)) (node (node (lf 81000833945388945089052676) (lf 94568603549726) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 16846225512) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 7969786163542802956324) (lf 114912724033677) (lf 114912724033677)) (lf 16577896665)) (node (node (lf 114910844559497) (lf 100067638165556) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 1130533261190987832) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061571222) (lf 3326247)) (node (node (lf 118208171532435) (lf 1130517864806744072) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 108860778528776) (lf 499755) (lf 499755)) (lf 1990885) (lf 3309933))) (node (node (node (lf 1543626759) (lf 7379517368183718068248) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912193109417990) (lf 1044920335634071572) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 134151425392676) (lf 44535120437257) (lf 44535120437257)) (lf 16040927441)) (node (node (lf 112711552966797) (lf 1294366) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1107975678689460260) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7969822198936891752496) (lf 14027432081) (lf 14027432081)) (lf 15638143161)) (node (node (lf 29139004497941) (lf 7822338321638029361206) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1130537660042870852) (lf 101716973625493) (lf 101716973625493)) (lf 14564384969) (lf 3473729)) (node (node (lf 31337759301641) (lf 738675560435449868) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 8560036922513145774088) (lf 2056347) (lf 2056347)) (lf 15638241445) (lf 3187075))) (node (node (node (lf 1677860873) (lf 6346391615862070296604) (lf 1677860873) (lf 1677860873)) (node (lf 3825524745) (lf 882790749182656534) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 108863999754296) (lf 128106595147913) (lf 128106595147913)) (lf 1990771)) (node (node (lf 96216999387275) (lf 109962706092076) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 1130534359494672422) (lf 131403384971407) (lf 131403384971407)) (lf 102762974726248130400632900) (lf 3391749)) (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 1130522267685158992) (lf 65424767508503) (lf 65424767508503)) (lf 2056415) (lf 3178833)) (node (node (lf 119307280490633) (lf 1130533258238197772) (lf 119307280490633) (lf 119307280490633)) (node (lf 175925887434800) (lf 108861046964236) (lf 175925887434800) (lf 175925887434800)) (lf 16040927463) (lf 7822104113566684741648)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 936833944174329870) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 7969930266636251168782) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449960523)) (node (node (lf 13624254603) (lf 7896107269240841109532) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 11812429872) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 129757942218856) (lf 13758980235) (lf 13758980235)) (lf 7986896983)) (node (node (lf 44531361882121) (lf 7527172397661583638574) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524526737) (lf 1107982275759226928) (lf 97318524526737) (lf 97318524526737)) (lf 65426915254295) (lf 3490073)) (node (node (lf 47832447049751) (lf 16845438984) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 1130537662861443182) (lf 3825655861) (lf 3825655861)) (lf 193520221225040) (lf 3195235))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 747682760227078164) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 9076536757075279380502) (lf 44535120453701) (lf 44535120453701)) (lf 1067481769849749676)) (node (node (lf 112709673787531) (lf 95668115193886) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 16846274670) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 7969876235535350530084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577798361)) (node (node (lf 936845489248256140) (lf 7822320306140008218676) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864357) (lf 1130538758749208632) (lf 64325255864357) (lf 64325255864357)) (lf 1777753) (lf 3359023)) (node (node (lf 118209782210711) (lf 1130531058946473992) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 129751499767816) (lf 1548459) (lf 1548459)) (lf 7315726437) (lf 3285391))) (node (node (node (lf 4765048839) (lf 109961363914776) (lf 4765048839) (lf 4765048839)) (node (lf 100067236438150) (lf 1098963531162615828) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333810761) (lf 108862791794726) (lf 57730333810761) (lf 57730333810761)) (lf 16040730801)) (node (node (lf 7527046286980976582794) (lf 95669054717996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026184060943) (lf 1130504672680280102) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469814947858) (lf 8560262128882793775160) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3129462)) (node (node (lf 46732801187861) (lf 1490998) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 1130517868967493702) (lf 134702859460773) (lf 134702859460773)) (lf 14564368537) (lf 3195205)) (node (node (lf 48929945329673) (lf 1130500272888872972) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 7969822176946659196936) (lf 499757) (lf 499757)) (lf 16443547813) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288637449) (lf 1130517865746268182) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906181) (lf 108864805060676) (lf 128107668906181) (lf 128107668906181)) (lf 16577880275)) (node (node (lf 96217938911371) (lf 7822338316140471222316) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 828759098861748272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 134704738771141) (lf 3178761)) (node (node (lf 99516339626117) (lf 7896161338824648720460) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 1130537660848177232) (lf 101717107957927) (lf 101717107957927)) (lf 1728667) (lf 3391829)) (node (node (lf 972878684850667668) (lf 1130538755796418572) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 7969786150348663422988) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 85771570872336))))) (node (node (node (node (node (lf 90117) (lf 86871082516496) (lf 90117) (lf 90117)) (node (lf 253979) (lf 738675560569667598) (lf 253979) (lf 253979)) (node (lf 11953868503918762827780) (lf 108861181181966) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15503777959)) (node (node (lf 110511187435657) (lf 95667980976156) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825606665) (lf 1071941933532561430) (lf 3825606665) (lf 3825606665)) (node (lf 128107132035209) (lf 118760544075846) (lf 128107132035209) (lf 128107132035209)) (lf 1675403390463279156)) (node (node (lf 783713206245908618) (lf 1409068) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 1130512369932877872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834406084) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 1753174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 1098997066737025112) (lf 100617327796375) (lf 100617327796375)) (lf 761941) (lf 3359067))) (node (node (node (lf 1409392645) (lf 109960827043856) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 1130531059349127182) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468229558448218118) (lf 127553281785876) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1639370194860933196)) (node (node (lf 24740957888523) (lf 116558702215196) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 16845930564) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 135255903092846) (lf 44535388872717) (lf 44535388872717)) (lf 16577880247)) (node (node (lf 79724190736521) (lf 112161863598126) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 1130512370469748792) (lf 3691421747) (lf 3691421747)) (lf 122610110881943) (lf 3408159)) (node (node (lf 87421443301511) (lf 1130500272620437512) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 81372987424776) (lf 3825639449) (lf 3825639449)) (lf 876645) (lf 3211625))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 98967590576260) (lf 882790749048438804) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729796874311) (lf 107763145932836) (lf 57729796874311) (lf 57729796874311)) (lf 16040943791)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 828752501791981604) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8560262117887677497380) (lf 1712209) (lf 1712209)) (lf 2007225)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 972885282054144068) (lf 101716973740197) (lf 101716973740197)) (lf 5973385289) (lf 3359035)) (node (node (lf 7896026202252887867526) (lf 1107970729612066824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 6493992579054663139336) (lf 1564827) (lf 1564827)) (lf 7315693637) (lf 3277173))) (node (node (node (lf 10134610055) (lf 112160387203096) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 738675561106538518) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125765) (lf 108863462883376) (lf 119310502125765) (lf 119310502125765)) (lf 1941681)) (node (node (lf 17043571204103) (lf 7822230229749414133804) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524510351) (lf 1130517866820010022) (lf 97318524510351) (lf 97318524510351)) (lf 14430134419) (lf 3219847)) (node (node (lf 99516071190675) (lf 7822338331533634011208) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1130533262130511942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827037) (lf 3162439)) (node (node (lf 10330573028832560971784) (lf 1130512367516958732) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058221) (lf 8560262102494514708488) (lf 12685058221) (lf 12685058221)) (lf 7047274567) (lf 5756068777307456864272)))) (node (node (node (node (lf 1106053) (lf 7527046280379342618640) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 1130500273023090702) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 135249460641806) (lf 117111747322053) (lf 117111747322053)) (lf 1908967)) (node (node (lf 900803497552822404) (lf 98966515908636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920724719606016802824) (lf 1107970730551590934) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 8560226109437932765320) (lf 134153707094086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 134706483601589)) (node (node (lf 9346855575561) (lf 7379508373079091216430) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 1130522265537675312) (lf 26941189365777) (lf 26941189365777)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 17044108140563) (lf 698136016694919176) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 1071984265065775208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755165) (lf 3375457))) (node (node (node (lf 4630683653) (lf 112159850332176) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 1098963530759962638) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118210990497927) (lf 101165136543766) (lf 118210990497927) (lf 118210990497927)) (lf 15906726093)) (node (node (lf 24740957888517) (lf 116558702215196) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 14496784472) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 7969741127546529169444) (lf 130305886871749) (lf 130305886871749)) (lf 1112522164304265398)) (node (node (lf 97316510998665) (lf 7896161322331974303790) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 1130522266074546232) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 3522847)) (node (node (lf 118207768879239) (lf 1130511267736879112) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 96766150443016) (lf 12416639157) (lf 12416639157)) (lf 1594336947366314084) (lf 3195245))) (node (node (node (lf 1543577607) (lf 95667712540696) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631049348) (lf 936833944576983060) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 127554355527716) (lf 57729259986953) (lf 57729259986953)) (lf 1958125)) (node (node (lf 95118293049477) (lf 112160789856286) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1044925283906158628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513254010118275088) (lf 8560081975002093977638) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1908953)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 1130533261996294212) (lf 134702322573461) (lf 134702322573461)) (lf 119311441764553) (lf 3375425)) (node (node (lf 13745439023113) (lf 698139315498287116) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371)) (lf 15906709733) (lf 3252619))) (node (node (node (lf 13355901063) (lf 7896161310237346398232) (lf 13355901063) (lf 13355901063)) (node (lf 3825606695) (lf 1130500273559961622) (lf 3825606695) (lf 3825606695)) (node (lf 128107132035271) (lf 134152230699056) (lf 128107132035271) (lf 128107132035271)) (lf 15638077617)) (node (node (lf 9961376916589078724614) (lf 7822239236948668891180) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403519221903) (lf 1130531060959739942) (lf 131403519221903) (lf 131403519221903)) (lf 48933972254741) (lf 3293443)) (node (node (lf 117110136283283) (lf 1638472) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1107994370387132486) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3293511)) (node (node (lf 119307280507017) (lf 1044920335097200652) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 7969633027961332547596) (lf 12819292319) (lf 12819292319)) (lf 7449927719) (lf 7379382255796850196496)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 1130511268139532302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 8560027918612425900046) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481)) (node (node (lf 1006739467) (lf 7527172387765978988572) (lf 1006739467) (lf 1006739467)) (node (lf 10994736874783114616842) (lf 16845668388) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 135253889826896) (lf 1663051) (lf 1663051)) (lf 134705544077493)) (node (node (lf 44531361898505) (lf 7822239238048180518958) (lf 44531361898505) (lf 44531361898505)) (node (lf 401453) (lf 1071953478740197424) (lf 401453) (lf 401453)) (lf 48934106587159) (lf 3162391)) (node (node (lf 47832447000599) (lf 698140414741495816) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1130538761970434152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 121510263619740) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1179664) (lf 10000343173) (lf 10000343173)) (node (lf 6778429477) (lf 1130485979774369812) (lf 6778429477) (lf 6778429477)) (node (lf 1035945575462789254) (lf 135249997512726) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676909)) (node (node (lf 81000834017446539126980612) (lf 7822194193255813709854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 15838961772) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8560081973902582349860) (lf 130306155323533) (lf 130306155323533)) (lf 2023657)) (node (node (lf 792713258540826760) (lf 100067638165556) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308920467) (lf 1071957876786708536) (lf 16308920467) (lf 16308920467)) (lf 9076770979996205891734) (lf 3457321)) (node (node (lf 118209782145171) (lf 972862740790706184) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414163271698956314) (lf 114358336749576) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1925351) (lf 3162479))) (node (node (node (lf 2617368583) (lf 7822239225953552613400) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 1130531059751780372) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 135250937036836) (lf 57730333745221) (lf 57730333745221)) (lf 16040927409)) (node (node (lf 6346382602072256233604) (lf 7896161313535881281566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060971) (lf 792724804284579878) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027399313) (lf 8560118009296671146032) (lf 14027399313) (lf 14027399313)) (lf 1108019664322756792)) (node (node (lf 46731190542357) (lf 112162400469046) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1107993270875504708) (lf 134702591025317) (lf 134702591025317)) (lf 14564384921) (lf 3506497)) (node (node (lf 48929945346057) (lf 747682759690207244) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 6789194527430081380360) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676933) (lf 3219847))) (node (node (node (lf 4899151881) (lf 6641539521041959993372) (lf 4899151881) (lf 4899151881)) (node (lf 7046897703) (lf 1130511268676403222) (lf 7046897703) (lf 7046897703)) (node (lf 119311039013061) (lf 118759604551736) (lf 119311039013061) (lf 119311039013061)) (lf 7986913395)) (node (node (lf 87420906365063) (lf 7896107278036934131756) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 1130537658029604902) (lf 105015105872015) (lf 105015105872015)) (lf 102762974726248130400518164) (lf 3424517)) (node (node (lf 99516071190661) (lf 116561923440716) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 1044949473161969744) (lf 65424633258007) (lf 65424633258007)) (lf 1826971) (lf 3211601)) (node (node (lf 119309428007049) (lf 1098963530625744908) (lf 119309428007049) (lf 119309428007049)) (node (lf 21475328056) (lf 114358605185036) (lf 21475328056) (lf 21475328056)) (lf 16577798375) (lf 7895891089861657165840)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 1130517865209397262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839556) (lf 90169885884436) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040960235)) (node (node (lf 11476787339) (lf 109961632350236) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 16845766704) (lf 11745452171) (lf 11745452171)) (node (lf 128656552321162) (lf 130857453863016) (lf 128656552321162) (lf 128656552321162)) (lf 7986896951)) (node (node (lf 44533509398541) (lf 109962840309806) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702701) (lf 1130538758212337712) (lf 11879702701) (lf 11879702701)) (lf 65426781003799) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 738675560167014408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 466999) (lf 76974940848136) (lf 466999) (lf 466999)) (lf 23623073880) (lf 3228003))) (node (node (node (lf 11074117765) (lf 86871619387416) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370608644) (lf 1130494775867523092) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933166964805) (lf 8560262110191096102934) (lf 48933166964805) (lf 48933166964805)) (lf 1957999)) (node (node (lf 95118293049483) (lf 98966650126366) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577765) (lf 16510050422) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 8560172045895129923620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577798329)) (node (node (lf 936845489248256136) (lf 7896107282434980642868) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864341) (lf 891820488761327684) (lf 64325255864341) (lf 64325255864341)) (lf 5973401685) (lf 3457327)) (node (node (lf 118209782145159) (lf 1130533257969762312) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 130851011411976) (lf 1548443) (lf 1548443)) (lf 7852597349) (lf 3309935))) (node (node (node (lf 9597689991) (lf 7822320290746845429784) (lf 9597689991) (lf 9597689991)) (node (lf 126456052433063) (lf 1130537656821645332) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852041) (lf 114360350015526) (lf 48933703852041) (lf 48933703852041)) (lf 1941737)) (node (node (lf 7527046286980775231620) (lf 95669054717996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 882796796832153638) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430150867) (lf 7969885260326791331908) (lf 14430150867) (lf 14430150867)) (lf 3129454)) (node (node (lf 46732801122309) (lf 7896161326730020814902) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 972886381565771846) (lf 134702859460757) (lf 134702859460757)) (lf 14564270233) (lf 3227973)) (node (node (lf 48932092846101) (lf 828747552983023628) (lf 48932092846101) (lf 48932092846101)) (node (lf 499741) (lf 8560117987306438590472) (lf 499741) (lf 499741)) (lf 15369543845) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 7527046286976412385308) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046832165) (lf 972862741730230294) (lf 7046832165) (lf 7046832165)) (node (lf 119310502109321) (lf 127556503011396) (lf 119310502109321) (lf 119310502109321)) (lf 9224480056519836713138)) (node (node (lf 96217938911367) (lf 7896125292435443646508) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 1130504673351368752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307415701) (lf 3211529)) (node (node (lf 117108525670533) (lf 116561923440716) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 1044953871208480856) (lf 105015777091751) (lf 105015777091751)) (lf 2056395) (lf 3490135)) (node (node (lf 7969822186296669536392) (lf 698139315632504846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412161093) (lf 6051198666989325418510) (lf 46734412161093) (lf 46734412161093)) (lf 16040911047) (lf 85771570872336))))) (node (node (node (node (node (lf 90119) (lf 86871082516496) (lf 90119) (lf 90119)) (node (lf 1286299) (lf 747682759824424974) (lf 1286299) (lf 1286299)) (node (lf 11953940561512800755716) (lf 114358739402766) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1908841)) (node (node (lf 684626317392527492) (lf 95667980976156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897713) (lf 1130534358420930582) (lf 7046897713) (lf 7046897713)) (node (lf 128107668906121) (lf 127556637229126) (lf 128107668906121) (lf 128107668906121)) (lf 13724904574675183108148)) (node (node (lf 783713206245908614) (lf 7896161321232462676012) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450033) (lf 936845489918836784) (lf 1450033) (lf 1450033)) (lf 8117540287063797563540) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 117661971955796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 1130537661385048152) (lf 105015642742935) (lf 105015642742935)) (lf 761933) (lf 3391835))) (node (node (node (lf 2483134469) (lf 7822320286348798918672) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 1130533258372415502) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504451858438) (lf 134150351650836) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13429720636300764741676)) (node (node (lf 42333143932939) (lf 117658213859356) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 13288824902) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 135256305746036) (lf 59928820162573) (lf 59928820162573)) (lf 16577781975)) (node (node (lf 97316511015053) (lf 116559910174766) (lf 97316511015053) (lf 97316511015053)) (node (lf 7717953587) (lf 936849887965347896) (lf 7717953587) (lf 7717953587)) (lf 135804250415303) (lf 3440927)) (node (node (lf 100615985504407) (lf 828747552714588168) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 7969669054559328321544) (lf 3825639449) (lf 3825639449)) (lf 876647) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 7379481339386699038744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125356406571173) (lf 1130511268542185492) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120453641) (lf 108862657576996) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023)) (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 882795697320525860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 9076770951952484466724) (lf 5436448841) (lf 5436448841)) (lf 16443580633)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1130522266879852612) (lf 101716973740181) (lf 101716973740181)) (lf 5973385241) (lf 3391803)) (node (node (lf 7896026205551489900678) (lf 1130538755527983112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 6789140484234552836104) (lf 2056383) (lf 2056383)) (lf 7852564549) (lf 3309941))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 747682760361295894) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147973) (lf 114361021104176) (lf 128106595147973) (lf 128106595147973)) (lf 15906513073)) (node (node (lf 25840603766799) (lf 98967589650476) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 972868789379727398) (lf 105015240155303) (lf 105015240155303)) (lf 16309182611) (lf 3227907)) (node (node (lf 117108257235091) (lf 112163608428616) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 1071965573368102982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810643) (lf 3211591)) (node (node (lf 84122774184073) (lf 936833944040112140) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9076770936559321677832) (lf 12685058205) (lf 12685058205)) (lf 7047274535) (lf 6346364587667236257808)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 828747553117241358) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907840344261) (lf 6789140487533087719438) (lf 125907840344261) (lf 125907840344261)) (lf 15638257865)) (node (node (lf 900803498022609030) (lf 100066027552796) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940896786848202788) (lf 1130538756467507222) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8560262138234951729288) (lf 135253218738246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547861)) (node (node (lf 26939175854093) (lf 98967723868206) (lf 26939175854093) (lf 26939175854093)) (node (lf 401455) (lf 1044931880975925296) (lf 401455) (lf 401455)) (lf 9003002018649834291348) (lf 3457297)) (node (node (lf 17044108140551) (lf 1130481580922486792) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925142) (lf 1130534363923857512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3408225))) (node (node (node (lf 4630814725) (lf 112159850332176) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1107970730014720014) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126458200129735) (lf 108861718052886) (lf 126458200129735) (lf 126458200129735)) (lf 15906726061)) (node (node (lf 42333143932933) (lf 117658213859356) (lf 42333143932933) (lf 42333143932933)) (node (lf 90671650296583557193433100) (lf 16846094424) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713566560397) (lf 8560036937906308562980) (lf 112713566560397) (lf 112713566560397)) (lf 2023669)) (node (node (lf 114908697043081) (lf 116559910174766) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 1044936279022436408) (lf 16308936883) (lf 16308936883)) (lf 9076798002144061571270) (lf 3309861)) (node (node (lf 118209782161559) (lf 1130512367248523272) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 101164197019656) (lf 12416639129) (lf 12416639129)) (lf 1892581) (lf 3244397))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 972862741596012564) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 129753378816036) (lf 48933703852101) (lf 48933703852101)) (lf 16040960177)) (node (node (lf 112710479093893) (lf 116558836432926) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 1062939682415673380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 8560118003799113007142) (lf 14027432137) (lf 14027432137)) (lf 1908921)) (node (node (lf 29139004465171) (lf 109963377180726) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 1130534361507938372) (lf 103916265447589) (lf 103916265447589)) (lf 14564384981) (lf 3408193)) (node (node (lf 31337759301653) (lf 1130484879725854732) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 6789149491433807593480) (lf 1400987) (lf 1400987)) (lf 16443580645) (lf 3277175))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (node (lf 3288653833) (lf 828747553654112278) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 135251742343216) (lf 114912455614601) (lf 114912455614601)) (lf 1712305)) (node (node (lf 9961448974183116652550) (lf 100067101294636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 1130533259983028262) (lf 96218744414351) (lf 96218744414351)) (lf 64327403610133) (lf 3318163)) (node (node (lf 86321931657349) (lf 7896161336625625464904) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508531) (lf 1130538759688732742) (lf 65424767508531) (lf 65424767508531)) (lf 1827027) (lf 3342663)) (node (node (lf 119309428007063) (lf 1130531059214909452) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 90169349013516) (lf 12819226783) (lf 12819226783)) (lf 7986798663) (lf 7526956208386795044880)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 891797947900542990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 9002749776382260445198) (lf 117111747289221) (lf 117111747289221)) (lf 1908937)) (node (node (lf 5033287691) (lf 109961632350236) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 11141341222) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156249423882) (lf 127557845188696) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 1103514964915290292)) (node (node (lf 44533509398543) (lf 7896026214343152943150) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 1130534360165761072) (lf 3288702993) (lf 3288702993)) (lf 65426915254343) (lf 3277079)) (node (node (lf 30238650327059) (lf 1130485978969063432) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 1130534364192292972) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 3539297))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 10403086356) (lf 29140078338053) (lf 29140078338053)) (node (lf 126458200121478) (lf 7305649325995941199894) (lf 126458200121478) (lf 126458200121478)) (lf 15906480301)) (node (node (lf 86321394720907) (lf 94568603549726) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 16846258284) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 8560118002699601379364) (lf 130305886822541) (lf 130305886822541)) (lf 2023641)) (node (node (lf 936828446616682632) (lf 7527172400960118521908) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 1130534360702631992) (lf 1482805) (lf 1482805)) (lf 9076798002144061472918) (lf 3195179)) (node (node (lf 100615985488007) (lf 1130522262853320712) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 118756383326216) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3211631))) (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 1130533258775068692) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 96768163708966) (lf 48933166948361) (lf 48933166948361)) (lf 1958097)) (node (node (lf 7526974222789667537028) (lf 116558836432926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189316623) (lf 1130500274633703462) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 7969930285327948841008) (lf 114912656949392) (lf 114912656949392)) (lf 2056435)) (node (node (lf 29139004465157) (lf 116560447045686) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 1130538759554515012) (lf 134702591025301) (lf 134702591025301)) (lf 14564368585) (lf 3522881)) (node (node (lf 48932092846103) (lf 1130494775330652172) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 7969786148149640167432) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 7526983236581629083676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046750217) (lf 891797948437413910) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035269) (lf 127555697705016) (lf 128107132035269) (lf 128107132035269)) (lf 7986896947)) (node (node (lf 96216999387271) (lf 109962706092076) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746023) (lf 1107976778201088038) (lf 131404458746023) (lf 131404458746023)) (lf 134704470319301) (lf 3514795)) (node (node (lf 117108257235077) (lf 117661435084876) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 1130531063778312272) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3244369)) (node (node (lf 828746454143238280) (lf 1130537656284774412) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 21475328048) (lf 127552744914956) (lf 21475328048) (lf 21475328048)) (lf 15638257863) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 7379517363785671557136) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 972862741193359374) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 96766955749396) (lf 1630279) (lf 1630279)) (lf 16040943819)) (node (node (lf 13624270987) (lf 112160655638556) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 12349300792) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 134155988795496) (lf 1679437) (lf 1679437)) (lf 7986667575)) (node (node (lf 44533509398537) (lf 112161863598126) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702673) (lf 882806692436803640) (lf 11879702673) (lf 11879702673)) (lf 65426780905495) (lf 3391773)) (node (node (lf 87421443301523) (lf 747682759421771784) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 7969624018563054534664) (lf 3825655833) (lf 3825655833)) (lf 23623073872) (lf 3309923))) (node (node (node (lf 13221601413) (lf 7379472332187444281368) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 792718756500865044) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 91270471270436) (lf 57729259987013) (lf 57729259987013)) (lf 7449960495)) (node (node (lf 112710479093899) (lf 98966650126366) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 16846340214) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 7969885242734605287460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577667257)) (node (node (lf 936845489248239752) (lf 109963242962996) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 1130512371275055172) (lf 64324987297813) (lf 64324987297813)) (lf 48934106603545) (lf 3277107)) (node (node (lf 6715326495144419672198) (lf 1130534357481406472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 134149546344456) (lf 2056381) (lf 2056381)) (lf 7047258181) (lf 3482023))) (node (node (node (lf 10134560903) (lf 109961363914776) (lf 10134560903) (lf 10134560903)) (node (lf 126455515504774) (lf 1107970730417373204) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729796874249) (lf 127554489745446) (lf 57729796874249) (lf 57729796874249)) (lf 15906709713)) (node (node (lf 7527046286980976582788) (lf 6715425585324827770924) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 1130511269750145062) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 8560262135479863541828) (lf 16309199059) (lf 16309199059)) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 116560447045686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 1130522267014070342) (lf 134702322458773) (lf 134702322458773)) (lf 977398781112287384) (lf 3260741)) (node (node (lf 48932092846089) (lf 1130504670935449612) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 7969876220142187741192) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 94568469331996) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825508361) (lf 1130522263792844822) (lf 3825508361) (lf 3825508361)) (node (lf 128106595131529) (lf 134153572876356) (lf 128106595131529) (lf 128106595131529)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 112161729380396) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 882802294390292528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134705007206597) (lf 3260681)) (node (node (lf 117110136348821) (lf 117661435084876) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 1130531064315183192) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3178841)) (node (node (lf 972878684850667656) (lf 698140415144149006) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 55531042086981) (lf 6051207674188580175886) (lf 55531042086981) (lf 55531042086981)) (lf 16040911015) (lf 6420178585559972954128))))) (node (node (node (node (node (lf 155659) (lf 6420241635954756255760) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 1130494775464869902) (lf 1302683) (lf 1302683)) (node (lf 11953940565910847266820) (lf 118756785979406) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047258185)) (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046832137) (lf 1098963531296833558) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769540) (lf 129755660517446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443662549)) (node (node (lf 783713206178758790) (lf 116559775957036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719405) (lf 1130517867491098672) (lf 3288719405) (lf 3288719405)) (lf 9003002018649834406036) (lf 3293453)) (node (node (lf 7822230220957683957892) (lf 698134917183275016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1130538760896692312) (lf 135801968320663) (lf 135801968320663)) (lf 761885) (lf 3490139))) (node (node (node (lf 4630618117) (lf 7896107262643771342864) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 1071941932995690510) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1468229559387742214) (lf 135249863294996) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1639370194860736556)) (node (node (lf 24740957921293) (lf 1277980) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 16845946950) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 6494001601647080685604) (lf 59928551661581) (lf 59928551661581)) (lf 16577781943)) (node (node (lf 97316511015049) (lf 117659421818926) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289920813158069854226) (lf 1130517868027969592) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 119311441649815) (lf 3473695)) (node (node (lf 118208171548823) (lf 1130504670667014152) (lf 118208171548823) (lf 118208171548823)) (node (lf 466969) (lf 90169080578056) (lf 466969) (lf 466969)) (lf 942183) (lf 3309929))) (node (node (node (lf 1105927) (lf 7527055291976643887128) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 891797948303196180) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 114360215797796) (lf 57730333745223) (lf 57730333745223)) (lf 131407344877742)) (node (node (lf 112710479126669) (lf 109961766567966) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 891802896575283236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 6789194543922755797030) (lf 5436448785) (lf 5436448785)) (lf 16443580601)) (node (node (lf 14161207443) (lf 1474612) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1044942876092203076) (lf 99517816152213) (lf 99517816152213)) (lf 5973286937) (lf 3506491)) (node (node (lf 7896026205551422750854) (lf 698136016963354636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 7969732104954111623176) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 3162487))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 2617548809) (lf 1130494776001740822) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 118759067680816) (lf 110514274869385) (lf 110514274869385)) (lf 1908945)) (node (node (lf 25840603750411) (lf 7527091331768779194412) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524477583) (lf 1130522264866586662) (lf 97318524477583) (lf 97318524477583)) (lf 1744981) (lf 3260675)) (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1130534361642156102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810635) (lf 3227975)) (node (node (lf 119307280507029) (lf 972862741059141644) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 78074720927756) (lf 12684992669) (lf 12684992669)) (lf 7986864231) (lf 6641512492847125954576)))) (node (node (node (node (lf 1204357) (lf 94567664025616) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 1130504671069667342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342661) (lf 7231862345302922264590) (lf 112713432342661) (lf 112713432342661)) (lf 15638257865)) (node (node (lf 900803498022609028) (lf 7822239228152575868956) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154485291) (lf 11006148635) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769480) (lf 118761215164496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547829)) (node (node (lf 44531361898509) (lf 7527091332868290822190) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 1130531061630828592) (lf 3288719377) (lf 3288719377)) (lf 1761367) (lf 3195157)) (node (node (lf 30238650343447) (lf 698139315229851656) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 1130537662458789992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3440993))) (node (node (node (lf 78582687194285503361908741) (lf 116557896908816) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 1130538755930636302) (lf 1351717) (lf 1351717)) (node (lf 117661167575174) (lf 118757322850326) (lf 117661167575174) (lf 117661167575174)) (lf 130307900154029)) (node (node (lf 42334217805837) (lf 6420241643651337650206) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 15570526312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 6789194542823244169252) (lf 130306155323589) (lf 130306155323589)) (lf 16577896681)) (node (node (lf 114910844559501) (lf 7527091336166825705524) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 1130531062167699512) (lf 12282388627) (lf 12282388627)) (lf 8191327264458147414166) (lf 3227943)) (node (node (lf 100615985488019) (lf 936833943771676680) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 107761266884616) (lf 12416622745) (lf 12416622745)) (lf 1925349) (lf 3260781))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (node (lf 3691372583) (lf 1130522263658627092) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874309) (lf 130852890460196) (lf 57729796874309) (lf 57729796874309)) (lf 1958121)) (node (node (lf 112711552835717) (lf 117658348077086) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 1071946881670430756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 8560262118987189125158) (lf 114912724066449) (lf 114912724066449)) (lf 1777849)) (node (node (lf 46731190509587) (lf 112162400469046) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 1098986071620747332) (lf 103916265447573) (lf 103916265447573)) (lf 119311441764505) (lf 3440961)) (node (node (lf 48929945346069) (lf 10403020812) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 7969741112153366380552) (lf 2056363) (lf 2056363)) (lf 15638241477) (lf 3449251))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (node (lf 7046832167) (lf 1130504671606538262) (lf 7046832167) (lf 7046832167)) (node (lf 119310502125705) (lf 107764488110136) (lf 119310502125705) (lf 119310502125705)) (lf 1071986469257216176)) (node (node (lf 87420906365067) (lf 7527172396562072010796) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 1071947981182058534) (lf 131403384971431) (lf 131403384971431)) (lf 64327135043605) (lf 3326211)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 972891879123910736) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 3293515)) (node (node (lf 101715094446217) (lf 1062934733606715404) (lf 101715094446217) (lf 101715094446217)) (node (lf 175925887434800) (lf 96766418878476) (lf 175925887434800) (lf 175925887434800)) (lf 6912794663) (lf 83572547584016)))) (node (node (node (node (lf 80273610948740) (lf 6715425569931664982032) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873428) (lf 1130512367651176462) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026932878649892996) (lf 7969786151448175050766) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449976939)) (node (node (lf 9597722763) (lf 7822320292945868685340) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 16845684774) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 135254426697816) (lf 15772262603) (lf 15772262603)) (lf 2023543)) (node (node (lf 26939175837705) (lf 100067235512366) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 1130537658700693552) (lf 401425) (lf 401425)) (lf 48934106488855) (lf 3424537)) (node (node (lf 47830836371475) (lf 10402988040) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 1130537662727225452) (lf 3825655861) (lf 3825655861)) (lf 193520221225040) (lf 3162467))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 738675560972320788) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7969732112650693017622) (lf 1646665) (lf 1646665)) (lf 130307497500845)) (node (node (lf 95117487743115) (lf 95668115193886) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 15973179502) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 7305793448880598712356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023609)) (node (node (lf 7674638247921714299016) (lf 109963242962996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638579221) (lf 1130537659237564472) (lf 31339638579221) (lf 31339638579221)) (lf 9076798001593970114710) (lf 3457325)) (node (node (lf 118208171532423) (lf 1044920334828765192) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 127552476479496) (lf 1548467) (lf 1548467)) (lf 133056612319460) (lf 3244399))) (node (node (node (lf 4764917767) (lf 7527172385566955733016) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 1130534358286712852) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 1958065)) (node (node (lf 7527046280383705464964) (lf 117658348077086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 828753601303609382) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718232147) (lf 8560262124484747264048) (lf 7718232147) (lf 7718232147)) (lf 2056427)) (node (node (lf 46731190509573) (lf 117659958689846) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996881045) (lf 936857584546742342) (lf 103915996881045) (lf 103915996881045)) (lf 119311307448473) (lf 3178821)) (node (node (lf 31337759285257) (lf 792718755963994124) (lf 31337759285257) (lf 31337759285257)) (node (lf 499765) (lf 8560081958509419560968) (lf 499765) (lf 499765)) (lf 16443547845) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825606693) (lf 1130512368188047382) (lf 3825606693) (lf 3825606693)) (node (lf 114912455598217) (lf 135252279214136) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547)) (node (node (lf 96217938927759) (lf 112161729380396) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1130538757541249062) (lf 131403384938639) (lf 131403384938639)) (lf 117112149942421) (lf 3547567)) (node (node (lf 117110136316053) (lf 1671244) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512781245968695318) (lf 1130534362313244752) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 2056403) (lf 3195219)) (node (node (lf 972861642219094152) (lf 1107970729880502284) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 21475295280) (lf 135249326424076) (lf 21475295280) (lf 21475295280)) (lf 15638257831) (lf 6641530507245635469328)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (node (lf 157232243359766) (lf 1130522263255973902) (lf 157232243359766) (lf 157232243359766)) (node (lf 1468229559387750471) (lf 107762072190996) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 9224444023324234301610)) (node (node (lf 7453250302387237781643) (lf 7822338307344378200092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981860438154) (lf 16845832248) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921869) (lf 135255500439656) (lf 44535388921869) (lf 44535388921869)) (lf 13798700558169410289718)) (node (node (lf 10035244958226898321416) (lf 7822338317239982850094) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879686289) (lf 1130511270958104632) (lf 11879686289) (lf 11879686289)) (lf 12618104419557713788950) (lf 3490077)) (node (node (lf 100615582834835) (lf 1130494775062216712) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 78074452492296) (lf 3825655833) (lf 3825655833)) (lf 23623041104) (lf 3342691))) (node (node (node (lf 11074183301) (lf 7527046284777389129752) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 1130500273425743892) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 96768029491236) (lf 40136939708425) (lf 40136939708425)) (lf 7449927727)) (node (node (lf 86321394720901) (lf 7527091324072197799966) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 747687708499165220) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 8560181053094384680996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007273)) (node (node (lf 1204243) (lf 112162266251316) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 936856485035114564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5973401673) (lf 3391797)) (node (node (lf 7895918115861830975622) (lf 1098963530357309448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 135249057988616) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 3178869))) (node (node (node (lf 11208302727) (lf 112160387203096) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375686) (lf 10403102742) (lf 126456052375686) (lf 126456052375686)) (node (lf 57730333745161) (lf 135251071254566) (lf 57730333745161) (lf 57730333745161)) (lf 15906709681)) (node (node (lf 1171471) (lf 7527082324569524437036) (lf 1171471) (lf 1171471)) (node (lf 11142049619144025096206) (lf 891803996086911014) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14295916691) (lf 8560262136579375169606) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 117659958689846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1044943975603830854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761939) (lf 3293509)) (node (node (lf 10330573028832560988180) (lf 882790748511567884) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 7969885227341442498568) (lf 4094074909) (lf 4094074909)) (lf 7449944167) (lf 3506559))) (node (node (node (lf 110510650499205) (lf 94568469331996) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046897701) (lf 1044920335768289302) (lf 7046897701) (lf 7046897701)) (node (lf 128107668971721) (lf 135253084520516) (lf 128107668971721) (lf 128107668971721)) (lf 64328208916533)) (node (node (lf 711647915559436422) (lf 116559775957036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 1130511270421233712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 121510330671253) (lf 3326217)) (node (node (lf 117110136283269) (lf 117661971955796) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 1130533263338471512) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956932425629850) (lf 3211609)) (node (node (lf 972878684850651272) (lf 1130485979371716622) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 55530505150469) (lf 90169483231246) (lf 55530505150469) (lf 55530505150469)) (lf 16577781959) (lf 6641539514444890226704))))))
set_option maxRecDepth 524288 in
private def p26067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212723c0ef002d1b8e0f486e28e1f1e8c387815e859f017c173825c85930b241dc82ce9c8b1aa43694e43829607e2720c46f086138fe23384309c7b049c0424e3b80c210d271cc1271b9d38960158e249c6701846f4c5fb08610e462378525072136266e584229a17174c6f442f587d2342a177c05f1b1217f417782f51c6538de02f8ddc8e631d243984e3583e200cc7174e3384be0de61bc83d29c6300dc23d8dbc9c5f017c0454d3f870e34fa716c6e10ec938ae1bf8e298c02096a713c25f04ba0de41704dab8b2236aa472c5ff11c91de63ea87789c4b16f46e14e239a1e0fba27fc06d1a6113de27f84f69c43178c2114e1f8a2e109270ec37f1a49386e1be8d249c3302642bf4e1780ce10d26eec6011bb938560a081cf033537e60f78df89c2716342834007800e03b2708c5f500c210c23d5c7d30f55383e01b85cf1b0615640454e0d8b8a13bc34247098fa21c223dbc7cb0f6d382e15485c3094e37b2704c1f11bf137562e784fb1ba91d0e3ec87430765381e0a081cf09d600ac0af4e0583b213b42a44e039bea379a700c0750dfe1d243b684209bff17d423884308e5f1cbc0764dfd8d520e3a286c1e50115142628485650a1937ee37686849bf300cc0454df7884637d6076870b0ecd37ce2c782149be30f1c17c4def805613ac0a0840703361d5c389c7d10e2537a601e8de8869f0d3c1a283d29bdb185c3124deb85ce356a6f4c4b5082d379e2f484228f33013c6e9475f8fa61e642d546ed8dda1d7a3e3c7d10f8d37963ac80749bc71dac32087890f75378604b81250201377e16b86409bbb0dfc12f4ddb8042101a6c3c29d07a51d666c387589bb300846c04dd5808237526ebc5f71ab9375623c84189ba717b428a84249ba30ba46ad4dcf83e602326e6c6730d3d372e69387649b931dac6e486088a4715bc25b45218a4614842bf4dc98f121e9a6c0c5c509d2101a29ac4671b0114ce299856d0a6935060368d409b8f153c6e2c4db0a61370e27584069b83175c27c8d829b7f17b428e84249b7b07ac02e808a872317fc0308432871f0e3c1df83909b7700c40918d9a8e5f1cbc385c7cb0e1536e6007800b03791c563dc87149b6f1214046436980ce10c21b2c369076e0d92692c06d1a4936d60d385950a6136ce0b8858f0a0d2396292842c838b0f5c1ec88e48383071400981c09b6336c46d98c4b04fa31d26d9c281051231026d8cbb7175a09fc5d34daf8076090a6d6c143030136ae00a80bd1a051cde3de87368497176c12544f789ee15fa6d4c09701a5369e323866e9b4b0fa41c44da3828606fa6d0c1430309367e0be83629b3b025c07e4d9b812e035a3eec57107a51d060b48d9a86ef0ddc3ee87cf0e81366e2c78cea8433081410c4d99812e03526cbc4dd0cf51f063e987c09b2b025c07f4d93852e005a6c8c5ef0845363e02c84248f871ee43e14d8d86520f4a6c5c5fd0b6d36262fe805f04b9361e3e986fa8ec71d8c3e886f89b0b117422189ac9b0711ec6c0c037083119e62db86d50cf215fa6bfc3db07e535f63e887629af735ec6be8c5d04c6312a6bec27b04de30f26bdcc3f18d209a462a46778daa19da6bcc5bd089e101233bc6770afd35de14a809b01f935d66ba811b021a30126bacbe7022a2fca06ec1430305036606c800d01b933fe1f58cfe9adf35bc2cd4d738b1a102c25c421f8406063c10f4d718b3a35be1fa8d6d8f221e4c3a94229840e08a26b5c0351ad31764047c35304910236047800b01191b8e02e808c8dc3002437186e09acf16746b2c6db1ac71f5c3c547178f9e1c5a6b0c0011a3d1bf669c86fc9abf180c12e4d5d86fa097a27ec4f509fa15fa6adc5f704b9356619883d29aaf163425e47818d221b4a374c6e90f0215226aac043002d354e26d857e86b30d241ac83d28f8b11946a5470f8fa61c3a3d9c7d10f651bb637687c4944f28a4513857e9aa3176c02184169a9f1e243af4d4d8a1e15226a5c5f508613526275885a9a8f005c04fc20b013d0b8617282e107a5347e2a48d1f080d34e63dc87808e5717ec30182fa8def1cac2ce86f70f291c8669c87209a8b18ec17f4d438f1616726a0c603086134fe300825e9a7b050c0de4d3b87ce085a69cc7d90f1534de0bd8169002d34d60b28175002d085e2c782169a6716342824d318c0610d2130c60304c134be26d850a9a5b1d6c382c7cb0e0934ae0af8d298eba1c463dc87108f5b1f2c3d64d278fa61d62692c60304bd348e3d687cb0eb5348638e878c8ef71e4c3bd4d1f8eb21f4c3bf4ced8b2233b268ec7590fa61e8a68dc207041603fa68cc29505f5345e0bf84150a1934561c983c70605344e14a82ca9a2309a46294d0f8e9a1c763ea871c845703ec1154d0d8e9a1cfe3ea873e9a170ca46834d0987b6226a683c29507c60f4a682c3e502de33aa681c219042a0f940c24d0182ee07fa67fc207034a08a267ec5d70831040e081801102091e5e3f083f10eab1bdc3aa46df8dbe1e5c2d5473b8f7a1cea39cc7d90e7133ee0a1801699f3081c1154cf789b6141a67ac74b19e71f643904cf18fbe1ca63c987288faf1f643eb4cef8fae1f643a54ced840a03441f382188e3f0f6c100830907ea029c3a9820f0deb1bd438f4217840a05c410b4ceb840a085a674c2010b0e0f6c1064ce78406087a672c39d07ed338e30f83cd0afd) (q (ReplayFast.packedGroup 6 0x1c2c07680030eca349c6c0826b18821b1c6284bed97da09bc6254bed812a30fa547c5c30126009c15480b31a5a1012075c7b901d602546bd493984de330a3e5c4a11af10d561aa8d78812b19a404a40eb88e2311204ac0eb012a1ee43e58487187a1b3c67147cb88f63122075cbff187a025449c80eb19c506fe2dc8dc881d7311c3dc8437151e03ac29c87b9086e311467e8c291b221da43b781be843b1c7467441bf8d6e1b0c62987cb18a103ae02e87851c1e31146c887650ece1c2c0298bed012603ac10e81bf1b4604fc68b8c1a9a8f0ee410c4a8f8f7207a40f78a8e9a0716ec3044a8f80a614e421b8c45183633f46148d910ed21c5470a83750d6e314a289c5b90c11025661e8bff0f7211bc6718c490f72018421b8c471a0602543c28e0f18962fb43ec84a306ab1d6c3a384ca82bb0d5428140958f7207a40f78c4b00a6072421b8513014230a45478c1b00561dd427581410eae1d7436e87111a7202540ae4513886e311c6148bed0a26306a681c7b908ce310a671cd031895144e01580930946338a0aece0702ba15241ef8587041e144c2b0871a9a0709cc6204ce3828213ac36e8757080533162fd8434997f1d5c6be8d90982705ac0a447d9804e38923e5c3751b991ee63dc87cb0fb2304c6144cbb8b8a101a609c85912d2064c0c8894b182623125f4c3b507251b9637280ec8fb3340c5f486d10fb1305601b85cf082d1f666208d031caa2fa43dc87cb1852311c72b8dc11baa31441b28c1b039a1f625fec115187d24e62f285ef197d1ee63dc81f303e22ff449c8c150d8a396a60ac1f3006232ec606812b188230546254cbb83e631046258273187930e628e8cc4986f30dc28a8c38982b0a1461f4c1387d60892608c32b02912ff66238bfd1cb1303e49381991221303602f808897fb24e40188e4897f70cbc0a44be99caa338a3eac7d5196a32a41378cae92731f2c6238e4b0f7207c40f98e591caa351c5f48c0f17fa2fec6068c111976304c3628c1506ca0cec2778559127132ee02b8cba9a8f2fb462387cb1c961ee40f88e591c1e39546218c290126009c251805112d2208c03e80771a8e23140cb8c450dba1bbc3ab876d0b41397627789629cb3395472bcc450872310a372c70b0dc936262c68cc18a0a15d425c4cbb804e38942f18d889973017c3e947b99caa311c72587b91cad1f3e28b851919811ee63e780610f7232ec65c844f1985392e7258e5903e207cc6e08e5b86ca24dc72d8c409a8f089c2b68d469cb7306c19d8c509cb339547258e578f9625a467ecc451892145c61445018a0233f272ac061085d393e03087b89c9700dc724cd030b9e10642ac8e4900c2338a6a3c225044e0efc1e0856f0292351a724cd030f22340c3dc8ce399c6311a681cc471c9201846814e49988e10bc6814e3d8932027a68ac3e91a2932de25184048b4310142d084228f9738f402e87cb001e070c0df83eb196e00c401b8e4a9c7b32dc3e580311c7a311a65bc05d196e1ee43e58033006e003c62387cf03d606fc0e183eb19f215b42b1855d0d8a142a65bce4900ba1f2c00781c3037e0fac6238037006232dc725cc4719f2158c2b784b912c2310c2518bec9c93311c3e58037006232dc71ec07d1046383e5ff810f17d932de02e842f1c1e32fc2278cb6997711642268cba8f9701743e5808b03d231023e5cdbd0f96311a627c2a3066e1bc23e5c7cb00ba10bc6248bff19c6311402a89690a2a314c0448d3f021230f46c8826b0ece30fc385812b17da024c07682dd0ca6313a3e5c05d085e36f43e58c49188a312c4b4851504e6314c69f8c3c9c4b128c6bc4e0f888610e465d4def86b6140a68bc0230dc1340e62584431889338e62484411889213605a80168fb30cec42647cb8f9632f42218cc28fab1f54659826b19591f561398285194d1f4e17487d18bfa09723e7c7cf197a10e465c47cf889a110465b472f85ba1cbc12847cd8e2200223e5c459088232fa3dec60308651ee62fa84328f3f073c6f7479d80d2393a082c06302091e6e1028d028f2717a4320479188f2383a3c4c6d719c51e1e0328e4a8f0b00c4724478380b638f23bbc58d1a2d0836100820c8443080c110420f8402083a115c3ed04551dd62298e248e6b1e4c39a47498f261e4238cc7930e311bbe3a486ee8dff1d2437f44958f121252375c7890dd51dae3c4876a8e0f1e2438347338f7a1cca386c7bd0e1900be3e7802e8de71f5437946f18faa1bc2373c7d50dcd15863ec8560864f1ee4193476f8f721f323a3c7cb0ee913663e984d885271f4c14947038fa61c0a36ec7d10db916ae3cf85aa8e8b1e742d5473d8f3616aa2b0c7830ac11cd63c385608de71e142b044d98eee136224ac76f09290ece3a383b28de31d141d943278e7a0c9a149c735052500be379802e8dcf1bc401740098dce0022372c6e500111b7636e80088dd71bac00446ef8dde00226f9c2051be5379e02a8de69b6f07cc6db479988921e626cbc6d51b2d364602c8d909abb01a46ae41498412052233dc6d50cf5084e1028212842b081410a421b840a086a30fc6d70c3d089e1038226845b081c1164225840e089269fc0691a7d375e0348dd69bd701946f5426180da0982729c4b1082d39461e383c10715393e0e080f704b1041608281a504b139360ce80169c97049c0444e498256) (ReplayFast.packedGroup 6 0x19ea47dc573083a15e429b8ac514c62b44253851d11f5173e1e4857900862b2c2e78ac29e8f0f341e189d305f615ac2b9857d0af21e2479e83c91e8e3d241fc8f4104f609dc4db89a50b9f17dc2e78ddd0b6e1b1c33d4f499e8e261c15483bb079a0b2c2be856b097e3d244d44f4787760f341658f3d0786274c17f857d0ad600dc01a84bf054e3d1c0948f4311ed3d1e1058207079a0f0c4e980ff05fd238e277833d11c53d067a08043006e266a7a0c9a9006a2b126dcc37d1b71274e4e98f471e96266c7a0828704ba17dc5654f4b9e8e274c7a0827904f609742fb89b69e8f273c2b5857d1e7a00dc25f83bb079a0b2c4e982a7006e3d1c7a48ac49e8f00dc13d826311ee129c5a38d5b15b5274e2b5857d041608246aa84bf1e7a00d41dd83cd05963d1c4c3826d13a609742fb828713d53d1e1548f471e93129c47b4f47935209b456d825d0bee2b361438b4693df14941c642a7959a0a9c4f74acd854a0aa45664a27944e0b6416a8aee944f15f42b9856b0af2281416b8a269e8b082c10381069e873d0c25284a113bd3d0e4f284a7167d3d067a0826304f226727a0cabf04da266a79fcf3f04f609bc55f4f3f9596098c5744d1b8252346a79ec2090416005a153c2a713a13cee2698d1a8dd314543748dd29d67180c0368eb29e730d4c1224f37815e083a79ac645086118ae31586310b6d3cce2ca86a9037214c230ec6d70c3a15fa04ec58f013a025c2bf83bd04313cc62c38ed09cdf05fc7374f2f899a103c2484f2d836206dc00b46f38402161c3794f2b89b6152c2824f2985360bfa793c3eb0b2a06e41144f25892212242fa84349e47161c7854f2187d606941124f1f8b2a069c1134f1d8b2a069c1144f1b87d606d41124f198b0e3c2c690859a9e2f34842ce4f158c1a10a42434f13819a086a788c5750ade14c2787c2211e1b1c842cd4f0b87c2029c10743018142037c09c42fd86020f0417e4f0982e237ca77fc3e51dfd3c1e0b885049e0b031c10a4f0389c60522780c06504b13bfe0b782129dfb17541234d4581be351277dc5d5048936961298da48ef718cc31685b687e30e841f8451f8ef6147a772c3e7018a084c0b0816d1d8e159c03b80171b263b94093809e9c8706247214ef9818202dc00b4ef786520d8a77ac56f09793bce24c84bd09723bc62e984189ddf15d425e4eed82ee141a775c06505fd3ba626f81489dcf099c6654ee5818a084c16582c502da17541244ee389b614ba770c0c504253b7e0bb83629dbb019400b4edb80b6041a76cc3511daf00fc1244ec9827204f4162805b1d913b5631a80c905953b4e36c8cf104413b460a8820c9d9f05f46754ecd8d3a1b62765c0f705fd3b2601a808a8ef71dec3ef4ec7818a0862762c03f04853b0e0c4869707193b06035842e8e1b1c343934da383ca368a68fc1db09d600ac68f4ebf8ba23af601a82469d77393c23881ad0115393e2388e4e99f7018c67d4eb980ce37a265dc4ef19751f4603287d0830f00e442681869d6f007422a8dc29d6b00ec1234eab8bb63aaa752c03f1d493ace2ed80431ccd36b601f835704860f9c6d64eb1807e17641ae82489d5f176c021841a9d5b050c1a881849d57010c20c4d1d9a3a10126f0c2e71bc13aa62e784751ca53a9e0218e688a0301042804e53807a394a748c5cf1d213a962e88ea386a20922750c06d0f893a7e2e484049d3317d474c4cb78b9232da30fc4970c3d3a76194838c9d3701b47134e9988d60da274bc0691cd13a567498e270b5a0924123834305620b841e9837b04b13a4e15b834d04853a4623284169d1f006c0858e8a9d1b17a4027801b02323a242114e8b8092379c744c76300e90afe1a682be9c4b07cc7124e87890a00d46de4e858bb2092260dcc1b01113a0e19483e907193a062b185309cff16b42184e7d8b5a091a73dc3e31a2539e606484ba9cef06840a44e7580ba07a40454e73806a017c7344e718ba2091a737c6910a1139b60f28084857f0afc1214e6b8a2e11042124e698bee1744733c25f04ba092417a82469ccb176c1244e638bb6091a730c2b9048d397e0e78e5b989a145c374c6e90ed138b60a08093004638b272cc05d03d20212716ce2d1899395e01a82429cab00dc0444e4b805605043e68e069c931bbc3b684268e5f17ac3974e2588de022a70fc05f0109383e0308471011137360308dfe820b0b9c0824dcb806e11f40444d2d80b6021268bc16f09830f942c88cea897712ec2b384c099fb18d43374c398286391c6d147d185ee1f4261bcc370a2e30e2671c3eb071931462de80eb0fb1313602b8e1e97ff19cc6c0869f0ede1d7204ac09517fd311e01384a30b43132c3b987711a4e35f42d04c4580aa379c16c8df498870ca41af4c418c02097214ec29d0b6d30d63d1860897fb372c6f347b985b2190204acbfd012a01543dc84371892121423d8c4b1886178c614c5bd1b92108a60dc55b01092ff604a841d0f7214e45fe83f90c2a121a5fecbfd0f72310c23e8c4a97fb025402a87b9086e178c2118d7d0f422ff43dc84370bc618242dd86c318a12ff65fe828518812ff62f18055084635f43d08513189a198c61f47cf8f9e30d204ac09518892fb63ba80eb9a3a182204ac09500be34c204acbff187a311c04a8bfd01d61ee421b8bed090a11f461f8c43189201546c882d50ece))) (q (q (ReplayFast.packedGroup 6 0x17546b5824915b6091c1a882c3054e017c4158ea3146f15ac2bc847d1de21b44283482b85860a9c02d83c3079a017c17c89cf10562b145008a37144e01e44094ac59e760a9a415c57d0ad612e41538061139e2c144eb8afd10562c0251bc3cd07763b24046486b90d604b409882a700be1b34751486b8eb206242b9856b0af2023404284370902120c236804700b6017c297815d0a0a28e451b85d515b6091c1618ac5168e29445af886b16f52b162f2826f1412275c5848b011c5a28f251bc5790ad614142b981890a5e28dc5628ac710d62b241348b7a958f2d7c1348ac6958b2b141348b46946f29441348a3695b70aec77e4a398af215ac2828573031214bc5728adf15b628e4435c51709d6073c4354f598da20d8a06ac3cd0776081410580d501b200ec1634f57887e108a7aac12d006202227a9c209041601b400b4f518aaa123a7a5c2e71e9520ae2518439105601e44b0408f811e09247a7c3510a0d3d2e105820700ca041a7a1c6631e86192c7a54aef962609b45774f4d99ea0fca7a5c3cd07860a9c03282fb00b6081c7a5813d02053d2e153806500b6265c32e8db89e932c342258b009e8719847a14f4788ae117c5a14d5f80da357a7a2c74d07dd1cde39b87509e87198c7a14acf9bba14c250ccacf05022e2a4f2c7f9101a02bc41549c7938e2794085810f135d27964c3811313c9271e4c589c7023228627a1c64b079a0f0c15389cf05fe3d0c02f806900da38ac09b8f45061a204a7a2c5730af214dc5348b01163214744184f43879a192c1e182ff139e3d0c09b8f449e870f3432583c305fe273c1538f4300ee3d1654c8a2710253d0e09c82a7011a185479dc05f1d472a64557826f152936e66dc8ad3050e2ba26dcc26d04ea2c3259dc28315ad28062f88f3a82bf1f340af49cf854e2a644e7810d022e280402d89968f132cec3c4843d08a62d6a59dcb3b168e111c5a147899d462d7a3acc5d3006e11dc3c442a78eb23cf401a82a71b722a62751c43b16f50a9e1538aae9b7309ec5484005894600126a5ca9104ee2a72568c209041600dc00b4acd806a3cf2002c439004e132c6238773000a1c0c059475995322b447518d4b0eb20a9e32d82a68eb315f410482050ad6082c10389eb136e2dcc5af801b159a11140278f430eb20a945658d550972122c5a388930146005c01f8a5108061bec03a826d050607240e58ae91b722cb2201cd270dc2053c201475993d626dc5b98b5f159a3d0c0278445003615f410482050ad6082c13c8acb1aaa12e42458b47112623bc00b803f047a294449a815102b201d43ac84029e87082410584a3168e35545ab4d4b95a22abc30a8d4a9e77172c1e485790c3616dc36386bb0cf53a8e5688ea3155d3cd61418b2c9b7336e453f4ea38cba0a9a6fbc4eb0dd137a665d8dd91499346e13c828315852dbe1d58362967f09dc36689a4963b35f42878424935326a422b845d167d26a64d7844f13512b4654c8287132d2b3608e811713c9292e049810d1889291e02a8df6884b013c21249d38c36362a4e8c269158123e61be81c71c3614b20aec209040a15ac2bc818302ba060243dc23d058920fe027804d00962c045698e1b14d1202e144828115f23a8c5604789895e105a2e7c2dd15a50bde16e891c854f2a645598f3d07760f34165857d0ad615e42e782f7054e0aa43c4883f006e00cc25f850510f601fc47c8f4113a22cfc7a1811b10152746241827b168d23e615484a711f2202c4e9810d023627ec68d8a4a90f715e42b58037006614142be84bf054e0aa44e884a711f2274c526887b1bd2291a4e9c4eb1555274601b8aa091c7024c08680b290f715f42b583f9087612fc477483f85ee265a3c4c3bb079a0b2c79e85cf05ee265c1538037154215ac2be8037097e00cc01a82a9094e20fc51b87891496046c405807f11de098c21c8a39148e17f479a825c8f13129c2b5857d097e12046f488ef148e10f43c48a50907f20fc2408de911de2744552843d155d20fe4e88037006a00cc471820510f63cfc3e889d3107e05440a988df0d2223e24e9c07d1aea202a4e8c037006a00cc36288e3840a21ec1dd856b079215e41b3850b11be056447c42a7930e00dc01a8033054e274413d89eb0d7e272c4e889df077615ac1e4857913e60d9c28588e285ef273c2e78f3d07760f3416589d315a22b3458e828714423d1417b826d15d12c761438b1d168e010c5abc27915952c7608b843f0ce12b36566828716bd2b3608b857d0ad617ec218843708c212fc5668f3b0552284425384d310152b3608b867115992b464e98ad1094a0a1c5b94ad18afa15ac25e8117055201bc1dd83cd059604f44054a8f951e2d5c22d8b5a951f11142248b6e8f1315ac2be84bf0f1223f24e9c64f0b9d1e263288f428ce3129c54745cf87760f34165857d0ae60f0c2b583c90af21e244e982fb1e8e09e4143828315a2173c5678b8b0ce22cca568c3c90af227444f589db0ce317442fb8ddd15a1173e2b5857d1e7a15cc2bc8789079a0f0c4e982fb1e8e09e414382830b9e12fc17f801907760b2c3388aaf163a129c7a18e9916752c7615488f68ce319c45a385c31c16129c21f88fb8f62353c20246718bd20aa430b85f711f62b0c58e85d10b86382c2db87a90ce21b7a47dc5f7079215e46eb8ddd11f61744568c5b71e72) (ReplayFast.packedGroup 6 0x288400d81bd05fe2e2c29b8b9105b22b1215ec0fd146e36e41aa82c3054e01a415e435586aa2c341408ac086ab0a1c5ab401b8c3603f41e485791b7217f40ae8d5d057a0a1c13c8b5f144229fc565804f0222175416182a713d6002c00d80931b1609241a8835314a219ec0a08e2b05a21b9215ec0fd02ba3d245348b01161a20fc14085e31582108c2ea82c30eda0a9c4e789d70dfe002c00d80751016072c51e415d82ba0a241438af882bb3cd458640fd8c9205744cb856b01fa2c4c1418b3281fb057415e82c3132e15ac153835500da172c1c084b301f9172e5808283164112ce32e86b9151d03f62f4815d057a0b0c4cb856b0966006c1538047139e108c3b686ff01fa01d2259c9d70506276a07ec2bd05860a9c0ae89970ad60d54032806d070212cc35c80fd05060744534456b8d760e061c084b382ba0af41618997054e01a4031835514022bbc2598a0904da2812259c2a700c60f0c03483cd05f2273c2598a270b9d12ce099881287030e040ae89970bee1b341aa43818d9a172c15e82c3054e002c124815d132e0f341e183c90af20e341aa806504b60bfc30d85b70d1219ea1aac35516762b4a1aac26d04e22be2161c03b05850af60ae82bd1342266c0ae8b3e857b0af456086cd1a350af613e82790d9a2be20dec3cd078638ac7758ddc80332acc32f801881fb29b45068b211652276c0e98e8e81b3010c56d4019956615ac0ae8209040e0d5406c822f0baa2b6c15d803f1e72002c00c8245066a03f415e8f41136e26cc4c789bf0b7a114c6e184eb0eba1c4469c87c31c0e38344c9867313860e040de81c70392353215ecaaf04ea2a5207ecab301b2175415d8245066a0d5479c856b15b6010c01f8019001600ec117815d0ae615e447c8f4b1bba14c407e86fd057a288450e89fb145628447a384b31bb11bf653f8a71146229ec5458a870b7a3adc27586731bf519363e18684857b012415e8b7b1686279c5268b831e8e042c0e58de51bd10af615e851917222d4c52e85bd1d6e12ce6948e06857b12cc52e82bd13ed12ce0248509040e12cc5288a591486272c7a385e11bb213a45ff80930ec2234c0ca86ee89670af44f589f313be3d1c6ec86730dd90af60e980490216024c7258b47169e3d1c70286fd00e903f600c8f411366263c4c389931316381c0a0809300a21f3206cc15d132e057451a892701b2002c0328a0301fa0424085878913d503f62b5835502ba28d447c8a63124e2dec06c806d16be11240328a031596007c0e98e8b0c9a286206cc56b06aa057451a88f914c6249c565801f16f6074c02585730af237745c8853101b203f437c8075086e11243de8b5e81fb35f43cc8d3116bd001e003819a81b3057451a8927040a042407e8a030216044c4f58b73057a12cc06c48f9841215cc2bc820700d234fc47c492785022a421aac15d06aa26744938a5e933b269450a89b686ab05741178adb057600fc01d80430cca267400c8f4b06a915ae0ae83bb07921b3c51c85d515b60aec01f824506c61b144ce8f4b0ad5267651689b7133a09cc4d2456b8cca28e456d80430076006401f82bb045e1b3c0ae865f06ab0d542b58b2505122dca2b5c56b14420a24506456b938e15f42b584b9040a01244d48b2d13d62d1c5288093094611440eb889d00ea100c37d49a9938e15f42b584b9040a0a244ed813513c90d564e38019135e3d044c384a3136e26a41aa4a398d9e057451c89a5142a1b2c4db4a398d9e28e43658a5e9473057436589268f1308141058788946b28e451a89b694cb00e409a46ed8dda3832501ca210502280a531ca7f0502298a51bc15d132d28b65168a3694bf2cb41408ac2924f0a244934a3994722ba41338aca947309d41408abe946f2cb413a8ad6946b2674134899a945b0a241388ae8942b09fc144899a924f26dc13e8aca90d706b40fc40fd8416081c17380fc8f130af406942c38baa0b0c123415d90d6197c3c48a9500be057454c8acd1a951e260ae8a9d04d609943c4486b82ba2a74557827f050a1e26548882b153105762b9857902ba07240f781f303d2249c4358ddd15a214c450a8a2d0f7a1e2452f8aa5155628d45508abb00ae37da516c2090416020400b4a158bee0eb412f486b8d9a21aa493c15d03d207cc02d805f00c2249c435cea310d620ac54849278ae615e429783cd07860f2450086bb06060e4c4938a95145a28545b58b6516b60b741ba8519122928b655b820713a2287451689fd8a2e0dd44ab49d185ba303c45b49278ae60f341e183030af214bc53d89fd14ca29d45418a8b0a2a0b74493415d879a0f0c2b5857902ba274451c800b00b6017c02e82f914ca29a44fe826f04c60b5453f8a631d4a35ac51b8a31150e142c53884ef124928e64e882a700623cf24e8c82b02ba08241038a5f00ba06f41be89d0905700d456d415d82ba00c47a1415d82ba20ac3c28f429057057402f882b13a3197c548886b952a09a4557415d905621ac5648f3d00b6017c03089d1158e1b440c485730af214bc0ae8a3904c60252563ca0100c2017c02d86bb158d2b26415886b15a206241e68573078615e402d805f00c20be44e88a010d7614dc04a8ac704c6289c56f8ac515e92b1e2b981890af214dc1e183cd05f228245808ad316262c6416e8ac58a3a249a4e8cf3f161a2744569482b90d6)) (q (ReplayFast.packedGroup 6 0x348c07d805d04493a7e6cd81ff0d82380a74dce3b006a0d7a746c56d045939ae14d80bd1c79398e31d80df05f939862a584db1b4b102c69941b5836a3692726c179048309041b24a37946e1b6a725c3e5147a05f46f04e3b86be37641234b538ab62d4a716c3290d1e1a241c54d878dae361a715c4db0a96163420585029c53130c3374e0d836a06bc00b4e079bf601a417c4e058b1a33da1b9c6d906e6339a53fc6d514fd380e01c803b06c937ee17f82f90bfa097a6a9c58d1aa52e9e5db8ba904d22e9a6fbc00b020137a667a80310022034a574c59107ca2ba26f2c3d907e92d961f58b6495871a445614dbf8d22163c6df4de19bb23ad41af4b2999e61f5c5944dd986be17641b14dc380d6070a518c329146136fe0be8cf68e1b0d842ea8aa4823f1c3408f4db98fae1b62156c28f055933de2a68cf69b5716541164d1d8b1a12da37ac6f50fbd32ce13f8cca96132c241c64bc1979a2f0413f8bd098af15dc2b48504988f129c68e4bad988e2eb462b827518e9329e68783f297872f0c6598ee717ad2f0e5e182750502329a3d2c7ad0f49054e2c483db02a608326d1c05b00be0be26cfc1a91b4935161f183431a892f0e5e182691795367620d8eaf007a0b125b5c3e3047a2daa5fcc3e3047a2fe26bbc56f0176027a6bac283050e09b46664d6389c21a843448aaa9a9b357454582249a97154c2994d4986520e226a2c2b507a534c6114806319f134a61f181790196084a691c08519ea00cc1094d1b8ada08a267ac031010933c667189a7050a26e2671c9a315f60a245874cbb95f62b5413889a2996f35dc6ce82ca961318045844b2d9d9a06645964c47988e09cc1388bb6988f31741448ba8982b0d1c1e94b5f8aa62d7a607c3e3047a05e41af4bff80ba070a5fcc03105892dee14a82f91a32037c31d8b7b04412fbe17f82f90bfa2e4602f825e97172fe45ea810b182d2e0e019836496f733c436d4b738a721b4a5b7c3ed1a0d28363198a0c96d7032c1624b658d5206e41c64a3d8b1e28f25afce2904c20964034853296030ca458082f50daa2d7a314c32b02860d7a313c6970db1168e31485a30c4d2d7e19482f507d21b5c1c54b5b93660d925abc69102ee0d925a9c615091d2d3e31a82c8968f2b240544b4387b602a259fc03d0a092cee02d806303ed28de51b87e0966734942994b2d99e2339a594c6d91d86339a592c55b03f52c8638e831516331d341fa4b138db635141104b0d8ac63bd2584c06504b92c162c08d0496030f8c11f868f06c12a7630a8a9c95fb068c7264af980b6022257ac19d1dd12bbe2a784db1b650826104832b1a0d2ace07d8ab295d305e47894ae581ca088256fc4cd19f92b5e11e8d9895a719cc3764ad199f2025c5384acd9a461892565c16702f2005a564cd0f07e92b1e67a83f4958b102c25d4ac387ca367a560ccf504412afe034825c94bf103452f4ab7878e0ee41b04ab381f2005a557c163002d2aae196867a8ddb1bb44e74aa586c20d8c550c03f048d1c6638c8752953b156c3694a998656005a515c58d081628ac2814a4d82ee293254ac2fb15160bfa548c03d09212a3e01d8e709517019412f4a87843233ac01c8d9a950735d45f78c65021e300253fc32d07a529ee11f82c894eb3d3410f4a71845233e4031810094db1e846be8de694d300f420d4a63802a070a52fc4911c76121a52ec05f04b1296620584b694a308f41644a4d8816155c2844a4386860f4a51ec17d043503461f1859101a2086c1a882c89337163c4cd4a398532187a51bc75507e528d62ab8f0694630fac1e94a2d807639824e1c3e5138528ae2ba84b6944f05dc2844a218aaa05f42058508943b0e9c1fb438b8b6e286412a838a94331a8c35385b6942b0ca46714a1187ca33aa506c3e3063608fc14a82c69413190c32285b6930f261c7724a058872311a2e7c45f0b9d12ce24184b2857b115415e409d840a0272501c6031d35280602a8e0293f700346d549938d22264a4fbc5df0a2527ce0278f568ce3043433849eb87be3b424f4c31f1da9279e2228e8c93cb015c7354025804a32da4efc02b1b8526961f089a493b701946f045cb80c2172a016c02d1d3d275e22a8dd8939f00ac65d49cb80ba368a4e3c3e71d8d270e2c78ece857f00ec15f49bf80ae36fa4dbc5e905b2185c320422b840e08aa4d9c0431cc526be23e8c148f7b01b43de424b8086092a4d4ccf30fae1b646738697031214c24d2c58b1e6d26862c583f31a1e3cda4cecd511a160b124cdcceb0432025c69b499782f6086a4c9c32902fa2dba4c7c6a30d4e18aa4c5ccf30fae339c1b886d88153162c0544987818a3bfa493c0c71e1123e62c3859a91a727a44f3857e907f0e6c1fb412184421c34090480b87ca085a0afc0930046057a3e6c19119cd1f0e2cd87919ac61b623c4c51f0db11c463488eec8dfb35b42ce46bb834a0fac1c4464985f60bfc04b8edc8c37164410c40a98152083a2e7c5bd01d637622e5c46d1ea915e62ea82c1048d15ce23e8e108ad7017c3c844b389a230321e4c05d028607940e143c38412082c0de438185ba0d561ba8910857b07646a441bd8076005a0aec5bd080903f6230801b895e354200ccab3003203f451b8db906aa0b0c153806d01fa28dc1aa82c3054e05746dc806500d20f342b983c30af20af41438b5f14fe) (ReplayFast.packedGroup 6 0x3f161ba851d1f893f1e7e38b45089e2dc27e4cb2b088e2c8a7e3c45308b22d027e2c2d712293f0e2938ec09f833f04221844f16793f065ac843d16813efe7df843d088e2d127dfcb5d08a62cf27dec5510a593eee591805915b13ee62fd86469b4307946d04fb78bf2191a7dac6d70daa176c2db44018b8213a425084009f6716f42dd8b509f6301547104c6580be31927d7c5150bda1a7a7d6c4390942170c2118001080930f630b82ab0c4929965d3828104ea30f22e3c03314c908ee2cd8d6d07e500a601485c704753a161a98e849f57396c28b85a70a921a143e0877e8a1b0174019850c9f53031c25d4fa7857226ca7d2c1d30a2e1522547c2b9151d363e2f78d8e91f7129c01388fb1c152b265648ce898df04c404443fb87f631ba7d1c58d0a05060e0098182831f063c5e44fa195820fda76fc32907523b7a798c5870ff13b261ef820c99b701946ad4a358b1e28d2510c691144127ee10289fa95eb04ac764499382ca2bd2272c3e513250f361ef8f3086670ccc27243bb879a006431083bb0595168621c85a09873018c61c436787ca2b2c54c836697a30f6c66d4bcf979e2f426b2cd650b3532d63488411196a141a7cfc3e1041d1bd637a8ce89f3b3e744b8853b12dd3e7629f854313092d5e1d78b569aeb004400580da99b7329c1074cd982c6336266ac4fb1a39334627c8362983303947874c058c0616da600c8d717d714ec46a4bb38e361c74679878d044204542ce4ba1807a105a5cecc1919a92e2e5c58b9d1742045c5f54a69896a29a2412cd7510492e7e6008bb3173e04746024be197c2306408e8ba094db29b44fb4bd997b2335c5ea828919a130665f08c1897bb336c5ee4f8f87b635c25eecbdd1f1e2f8a219c5ad08652e76086811117393e6e2ba85670a0d1e463c8859c95af0f8c1638ad705953e662ab848e9f2f156c2474bc39786290c58789a319e309d456a4ce399e2338a7cace031b31026e04d83d29f27161c44d4c69878e0ca454a4c3f801e0cac0b58e3a947b0f9451e4bab975631a41408c3e9827137c6094c55975631a413a8c549463081c5184825904a1faa678ccf105060a1c5974bcd959633aa5e5cbcd17953e460508cdd87b6083a66dccdb19ba10fc66f4f8f887a2f7a66dc44b08ae336a780c5d50c7139de75584ba9aeb151c2a187f099b3138c73b4c419e02310474e4bd997b20a0c1428be297b32f641438cd88b9b17342e8836090db35d44368541130935d62a28bdb8a7621ba44fc5870b0a160c44f49a187c226825e8ccb11992099c5ea4bcd9aea2f44137828517992f466ba8bd104d62f6a7c6c3e515322b2c1b14bcf9f1a2f3c1318bc69f1b09e41368caa9f1706245e44f898186005a609c32b18253e1e2ea8ebc9cef0cac73b4f0d878e0ee474d4ee79366142a5d9cc01022204545d94ccb8b0e1614450482d8b0a20b2661c9b30a0a0d742814cb582d6005a656c5870b0622aa557c039155d29a62e98a6897e700cc557808a97cf00cc1b3487f87b60f6443f4b9b97ce2e6c5f9810b17652e6e0878113173532a60308c65806a02225f3cc0517ce04645cf4c0198023b9c6324bc99e1a339a5e2c03515f1290e1a68a4297832f246548bc504d20a045e04ca997920a241398bc0978b2f1413a8ca897932f24656826504fa2f02656cccd04ce2f6a5e4ccb5195a09c45e44bd797ae330c1348281179d330e5e3827519552f5e6618be304ce333a5e9c3c707720d9a5e5cbd3198e332c1448bca97a73e1c5eb827317a53e1e13a827119a53e161ca81fc9a93018c0328d489f0716144654965899225927c0c3e5040a3dfe54c83d297c3044408a8be0900f0c5c4034f7d80c6016c0fd47fd862e0c343fe461b818e186a7bdc4c711f91c862ce872104413de67a682209eef132426389189eeb16142c1897a9ee715940a448af861a0c4c4574807861a0c4c40348258a8a2092778c3d9101d298e0088a6296271f5c679829506320fa458946878d0e3bc27b8c9a51a1e37927b7c9b31df636bc25d4f6d8352094c1c74f6b82e2086a7b4c58f04313d9e065816d042537de0068df69ecb3bd45ff4f63806a02122ebc5d70d293d8612c8a5d00d207d27adc59102da3d6a3cbc7971d993d7e3488ede9ebb00c40fa49978b1e0f9c06589969b8b16546e24f3587d23cd27adc0cd04293d5e0d281f89e971a84352877a8cf317fc33c4f49802a004c0804045882a0112043c46d010d1396272867a9e8f1ad4360867a9e8733cc3eb8b12968f0f6c5a3434186460e5c1a04f418746329c4f54f3f865e0e3235dc5f50b6d0c8614782df0de2093419086ba86ef1a741bb8ecc96133c840d28b090d753cf62ea8f369e77094c17c4f398ba209226cbc6871b2d3cde01a82489e6b33cc3eb8b29078e2c4a789c6a9035a37f46af8d4a958b13345624f079b4a15d46b94e6587be16240ac820c9a1b1c7410643ef808639921a0c3ef1a1a0d0277ec05b02013bd6007801301093bc634685b69d0b00ec7424eed807600e41af4eeb8ade33e2773c113175536e66dc874a855f0f641574ee584ae16da0c1c00b03053b7606e8e3a9dab0d8c01f83609da30bfc17d80651b29035e008800b01ad3b3e4c5871a9d9300c46064d33882a05fc6994d2387da348a763c58d097e15d42854ec39bd2021475ac03709753a8e2ad84909a47)))) (q (q (ReplayFast.packedGroup 6 0x2d8416a86b906a9292607e823f122a3f0436b86d502be28a62e889e38c1616da48ac23f086e0ef41e589b31aa23aac4f1808d02ee28a448a8b0708822c2c0f98a48922b014c02f823f07f210dc4d98fb51aa2278c0468a2916da3aac02d805d164e24525b6cae308822b9c0f98b70922b10dc04683c5079e0be42b8822d079627fc50d84410886287c55881f30d72153c2f8838912292c9e21b8053136635444f183c5079e016c02f82f905aa0c5c4094a29886e03f4029823f136635444f183c5079e016c02f82f916b2285c5708b0305aa27be08a881293c70f3c1de89e8847f03f421b83cf077a08fc046812d02622a9c4f1843d154626cc3ac82ca93c703f4029805b00be017411f8437011a04b40988aa7078a0f3c17c86d70daa0ef42b8857713de2a045358ebf0ba20b2c2db87590be617c453985370876278c3688a7c93df2a5c55383c5079e0be436b86d50ae20f2c2bb89ef1446282c2e885b70be617c41c98537145e3f1451449ef878a0f3c17c83c50ae208b436b86d5079615dc55885d10b6e17cc2f883930a6e274455c423f878a014c02d805d00be03f436b83cf0daa0f2c11f8a1715c229dc4f78b610ba219ac2db82f9160617cc16a835587260d545b649ef80a603f402f8ae104e62c8c0f989ee847f014c02f823f088e10f4593839504e62dc61de83cb15ce2b740f88a48964f0ef41e589ef03e607c458f8a499b820d8a4f7c0fd086e15a42bb8fbf1f923aac6b58f4e847f08fc3358ab0847f014c1e2805b0ae20174116805f01fa0f3c1e5857705f208fc55885f30be20e4c29b83af13c62c545058ad513a229aa4f1c3c507960e4c2b8822d122a299c1358a6e922b2454503826b141d24564f18ad915ee2bc428e837105b224524f1c9d104d62cd2326caeb04d62cba11fc3c5079e014c02d805f05f201dc36b86d50b6e174411f8807161d0e065b0815f969210e45ba4053886e00d4044808b079e15ec1de83cb00a6057c1c08b710c9a0fba1c0c57b079e10dc01a808900a6057c00a808b01fa0ef41e587af1c1207cc1c08ef91bc2090a1c0c035086e022c07e857b079e0224029815f0f5e07cc6de83c5013e049c078873118820e045518439154d0e065838b2704d62b8a0afcf550252027a029c035086e022c0e4808901fa0f3c1de83c5079615dc00b813f070227bc5b88f5502521cc419a8bf3029207a40cf8e9b1bf60b2c7b0875900a62c2c595826b15cd014e7e68ae113c6285c59e8a4900a613ac0af4fcd88762b7457f826b163d2dc621b8035011603f42b485770f5e0fbc5aec7111d5527be07e84370af615a44158131025612f46a887af8f5e27bc5ae843916e127be226843b16b11ebe59e8b4108822d12398c3cf077a090c12485d505950e066de8e09029103f61c08aa3086e03f43988ca9079e0ef44d989e91aa119366e089ee81fb0e0435d84370c9a2d242ed83ef1aa230145758fcb01b21cf45c480fd0b821ebc5c74fcb8d76176c73fcc050f7f2bac1368b0e8e7b15ec2b480d91f4e12f207ec64d0d760e045a48fb50bf62e342b885690dae15ec1e885db0cf22e4c6028aeb0bba10dc75583ef01fa2e2430b87af0e7a2e3a3d7c3530f5d1cf627383350e791ebe1388b2e8e7b19cc342c6850dbe1efa326c381086e117422f873d051209d43268d4115b9193620e86d70af60f442b88569008626cc2ed83ef1f6a354475582a1180a19e419a85fb093a139c7e68ad915ee2bc46b48ded15e61ebc339864c96d3199457f473d8702107421b873d168a1b047d9473d87de3aac3488b688e630e0435d8437137226ac1f78eab0e6216ec34889c08e630e044d585db180a267c7da85fb137a15c42b486d70af60f4433c89c50bba10dc02186bb137239fc4d880fd0e6226ec3d686170e7a19cc4e08d6904e6269a73fc4371d56139c7da85dd07de0cd422c89b509f2270433986850f7e1b7c30b89bb04de03644d147319f6a17ec4de8d51093a26cc15080fd1bda26ea1c0c6d7079e15ec36a83d10ae20f142b483cb1fc2115c3988c050cf216dc2fd8e7f00d6019c030899507260c0c4c6899f138a0e044de4e7f9fc2115c3988c05086e114c2278e7f136219b47e3c99f04de268a73fcc05079e15ec1e58577006a32a41238e7f1b7a38240a480171df2027c0938129160e09bc5714e7f96e204c4585826f15cd27be70481f306c51cc67f0844f08a6115c1fc8437078a0f2c32389b11f8e00d4030808b1b7a07cc4f78b2704e62b8a323c5d90baa16b42de83c507960da473f804700d601b40308995133e26d44dd89c1131a179432389bd0c2e0b7439889c50d7a0e247e547318ce60dd42d582518e6209427f1c3cf0af60ef465485cb011604c404f82cb002e33641214fe18d762ac27efc335011607241e7857b079615dc094812d144627b404f8053002e2fcc09f814914a6057c6de84eb16f91aee2e886ba8c8f19643234fcb8daa17fc7e549ef9a4a27bc3de4fdd892210c27edc0210f95301636b86d51809188e3d5862299a33aac27d8cd09d5b00fc7564fd9887a273a5b4c5b90b762e5c5bc80fd16d13ee636b8fb88c8f1b5c1e783c50bf63ae417c86468d771b5c36a86ba9faf00ec15c8125824a366a7eac5bd0b72198c5a54fd384e62bb27e8ccd11d553f3e25384049f9b2b8c56e8ae101fa2bb27e5c5250d55) (q (ReplayFast.packedGroup 6 0xe541448273050a338c4d5899f13a219941aa85d91d6228b462b8991097e26241b8c4eb094e258a1aac9ab072a14e44e084e90bda2654082cd3f0da500063338053006a00042ec8eb11ad6091c55881050b7a0d545208273050a28ec51f866519720ae452a8a57139a27dc0138c46820b014c33381ed006a00042ec8d6b1562178c1238b1f0d6a09cc142862115ba2bfc11f8cb91c3e2d344fb87a11afa31346f38a73020a284a1aac0530cce07b455885bd0bc62fb2000c667156207b429c85770ad2140c01a8053079e0f142f18fb300022d441aa8c4d15120dc450f8e5915e604c41378b1686e300040f680530bc614e42bb85690a063ecc5a88355189a2a2401a8b3704e60a145798b171a7e19940988cb9172e387c4d88b9886ab014c3b2876b1a4e1e9c4ef8a5b06aa2cdc139828515e62c5c3328cb9172e27dc5cc43559db20d4421285d5047e3b12000c37100020d5435b81ed00a6178c626876b0f4e15dc20e85710a72062429786d5078a0f2c1c486ab0bf21524139826f166a2bec4fb86651661152656c8add09d217b21aac37103da3ecc29c85770ad2140c1aa8a9704e62a7a1aac5e3006a07b402983550a92299c1378a6b026210945f68a328a9300d402e81e91cb2134c045435594e62b7472c826f02622bfa000c37103da14e42bb85690a061da400084e909da29cc522835503d23ab2000c3710ed215c420e81ed0a7215dc29685690a0600d4333805316e6245428a896d000229cc2698e588003145402985490efe1df46938d7d1b0200046e945498ae2107429c85770a5a1dbc2a44915951a2bdc72c826f02622c6a2a4c03500a625b453085488edf0174533826f0cda29aa3b4c1ed1f66178c0298dc918990dc60f68fb30bc614e42bb85690a06014c02f891513e631343b4876f149e13a42768b55148a19cc7d7836b06e22e4458f85ad1db1293e28b8571083a14e42bb852d006a014c72d8a6112d927ce2b8841d03da14e42bb85690a063ecc48a852d00be00d402983cf078a27cc50f8a8d14e61454274896d149e29860e484d30109293e28a8d610dd1287e02f8e5906fa04a40988dfb14b927ce0f685391f66245433386d293633ecc01a8053077a0f2c4fb8de70c2e1e8c3d589b103ca0d8c12482430b5a0a8415c82cf0c4a27242538a1293630f141e5838d13fe0b9c52e49158bc607b40298e370c0234fc48a8c4d14de0a145358cb9059e2a146f389fe922b178c0298dc88d6b2c7c5a5828516d117b60ea8e5a83db014c0f685ed122a1ad45958b87051209cc14289b515ce2c2c300866519720b3c5bf8b8114da287a35ac9150bda07b435a8b39051209cc14289c515ee12046328131153517b60f68abd0d7a17b2307cfb30bc637222f6c1ed0d6e2e1a212c03506a207bc77a818483db199c20e8a7703da10945be8a4f091910963678a7683db29dc3078aa30d9217b4333805314c226c40f684250b7a29f42738ead15c6270458e87a11afa27ca58ec0530c1127ce2f689f295c716f42f684ef0c121e846be89f3132129f621285bd0cce29840f689b10d9217b402985690aee29f476c850b15c627044c880eb139d2b8e6ed855d163a1d5a53ec0530b5a357434089c104ea2bca340c5bd0ce618243d187c10d0110963338a6103da26c436485ed00a615a42bb8b8f137217143398a7d0eae35f4212850f0aba142c76c85d517121b7c30b8655171929f62e28053139e376c52984e71d59298655880530bda16f430487a11afa26fc530460f8bda199c0298b7d168a16f43078a7d1b9226fa307cb450cce2df453b8a4f136a00842de8053050e183c58584050cca19646938b7f17022ab63d189f68c1f15ec2b885690aee09d41438ae71616357433285ad16fe28b43074a7794ee2ab253cc8fb13d929de48a8a770cce16f42f680530c121e846be89bf14f219b46714a799362298253bcb1f0cce2d24336828515fd0d561aa8adc949f00d45a285bd0bda014c2b485771ad6140c5c286090f461e846938d7d1fb226fc5278a7d06a2368250dca251696015461449d1937619944d149b1806a12046de499996620a244dd49158cce2ac2469c66515691cc6098808c8c1f129c469423f879e0ef439840fd8c1e16da029c23f122a0fbc21b8eab00a603f43268dd5154e26642248aac922b014c07e8aa7133210fc55147af8af615a425c82c3096d19361de8569079615dc3488f590a0d08fe55880fd00a62a9c225899882bf36144d8844b16b1014e07e8437079e0ef401a8053047e3ce412183ef049217540af8b611f823efc326808d0e6304b409882ca8c9b017c57081f304e62c8a0afc23f07de00d479c805300be03f421b815f0f5e1cc4096808d154610f421d8b0f16fa07cc32647af81fa08fc1f780351e72057c029805f02621ebc21e8ab08f5f10dc5a48add1f7e373c1aac273163d08fe1e2805300b615c402e822d00be03f421b83cf079615dc11f8355122a29243d7815f0d72194c1c98537060629dc21c8a1b15c629e44e88b7694ef0f3c1e283030ae208b456e8a1314e627445a64a498e7a35420afcfc102bd245611f80fd122a17442ed8fc116c1245607e8355105608fc01a84370af615a412382b9097a35443d78fc10d962d821aac05300b603f411f805d00be0f3c1e283cb05f224543d78fc11492285c5708a771606) (ReplayFast.packedGroup 6 0xdfc218846916c22d244dc85c30866172c53c85a088d31aec4d684831d7e194411f846916cd10c61bf800108622d8436680010ba21b5c36a85b70b4f2c8c2fb827115c110c635d8ab106ff10c4554837f0b4d183e02e8e6c8b4f000455385a10caa26f22d0c46d1c662ae21bfc43115520dfc000865516cd0dfe2188aa90b422ae432c837f050e33c22d0c4311552168432c82891669168603784d688632aa4218866d15350c1e36a85d91d620c1a2a4cd27155911a601a863b00a60f3c1e28c6515f22b8450b830305ba246a219c389153510c655483710c421094218803500c211b46548129047e3f8c21982468863152414389aa86ff15c42bb86031a4a01b470d837f086210d423485308a932aa421285df06e216e402988fb0a920a1c4c48e85138203ac2ef8053139e264476c85a109d21a044e2826f1c3a267a2d0c9b508d2191a2a4c30509af1814671442580022a9a1b8c00106e219845b143718d760dc45a48b890baa19946028b0f15d609b44dc803500c211b46548fdf04910dc64698370871311b40988ca886e30dc460285d51a8211b41c44371953609bc54b43078d9215220dfc6d71e0104962de89cf0dda349c2d38c3481ff2b341aa400186e21b5c36a81250002174448a400181fe06fc25084a300022e2416189ec800304943258125000203fc0df84a30eba178c25080531435000607f81bf0942128c00087af00a61dfc5c489f1145a3f5c2ec8a250c1e3ec20dfc12501fe00043d78053084a06fc161877f13da1df43ae89c8837f109409280ff000210740298657037e2e2458789ed060e288c3e88aeb04da09ac4dc8b2f00b6048c7b186b517890c1e2e18055022a132c2d087730ee2000c3d58d271afa1c247d680ed0b4a0c1c31241bf824a195c21280ff00a6178c2de875d0ed2178c0298a2509ae282c2fe8287050a26345078e371aba28bc4ff81bf137d1d76000841d0fa21e2401d879d15aa0a1c142899f0eba2b623cec03b0002107413a826f04e6268c57d875d80b6048c3ae8f628f13276413789d48efb16f42f187699b923ec2212c12501fe1da40298657084a2c3a3b4c76901fe049400087af00a602841e783bd060a0b2c31c841d084a2e2451182a90fa223bc575848704d61b3c59747698c96049231cc055021e281226bca23141609bc50344258bc63142092c12515710b3e0918cf4824b00043d787690dae1b5409285d50c721dec07f82c300021ebc3bf86d70baa18e415084d700a60b3c25189d9050a0a1c13789dd1312275476c8d6b006a18040f689f5049227e419a8ad2859f03fc16180010f5e1dfc36b85d50c720a8426b85bd083a014c4b08487091610942028d27059d135e4f68b0f02360012212c77f0baa0b0c0158027139a10944ec8ed9050a2772167c0350bd2014c3b287730846132c02381091835049600080ff0ed217a4029866f024a16b451682cf171231444f842cf81fe00043d7841d00a6170c2508961090e122c29c8035059e091c3b282a10f5637b2092c0ff00021ebc09284a112ed0b3e30b85c30bd23eb4211841f0eae015c36f869909ae1e22092c0ff00021ebc20e8053171204944f884a30fb225843ab848b1afa3ec46c88a25059e2bb2092c5e900021ebc029803b0572049450d47698dae1b5451440ff8ed22d2407f865b169503fe4b18b4d0bd200043be8769169217445a087af00a61b5c36a80fd0f3a12943dd89e10ed6025c6c8842315ba011c02780570bee2a2c4d58a7302463d8c0d280fe92c71da45a485d10dae1b5448ac5f10b6d1e763b48b490ba200045a087af00a61b5c36a80fd094a27845168aff0f3a17742f885f7169a2b7430b8dde8f3b1b5c36a85b681fb03f44b0477d8ed22d242e880011682014c50989150ece1d1c3be879d15fe28b44f049158dae1b546c88de715ba362c5a6477d8f6e26dc3278b4c8ed300043d780530bc61da45098fb10ed61e9c3be8aff0efe144c5a5479d894a043c265477f8dae175415d86388efb014c1428287163e26ac6b58fb30c111da62f180530ed22bfc142828704de2c7c4d58add006a016c6b58ddd1f662d5430487a11afa107c4df850f0a2a29cc5a281eb1cb21dbe1be879c8ed315c43b48b1f051209cc4d58add00b6049c1738f6314ba33fc08147698bc61814000841d00a61da44d5804f1c421dac3d38fd50c111da601a805b024e1e0c3aec0890d6b07cc24344258dae1b5416185d501fa27b21b8c00115510d560138fce857b1e8c3d08d271afa3eb20f6c4a10946295416189cc800307b429c8667083a014c36a8001091a0d545a489b9009e0dc42ec8eb118ae294c34a82bd03b213ac1a981fb0dd22cbc5c982711a7e2baa1b8c66706aa2d2400089b903da014c5c784e913ae1d5c3ae8d7d1a721e647d28b93150234fc57582710d6e2cba1aac5e3000207b40298355135609d41438add15fe19643328b4d169627dc3d08d7d0f3231345aa8d3f14e50d561aa85e30cce07b429c841d0002123436a8371084a1764758854986a6315c34a442583da14e43338001083a12342f1835506e2014c336842513820a1c58b442589d2173c35b868113890e264dd828716210dc667189a70cca26641b885cf166d0dc629c80530af615a42ec8eb1145a315c52084bf06e227721aac5e30cce07b429c841d00021234029857b0ad2))) (q (q (ReplayFast.packedGroup 6 0x3ed428185250bfa0b545b08b0304de2b8216ac0011f6a14942fc85fd136618841e783bd01fa0b2c28181bf07de010c02985690aee11a416a80c9016e3544757847b00f232d216ac2d51cb20c1a16ac3c5079e0be42b883cb0aee08b429b8393080211ec293853d0b4227bc08a82d5100620c40cc8a668b43281c4ff8375145d14f6488830f103d149e1e283cb07262c2c56a8b1b13fa29aa292c62101fa06fc714446980020fbc02183cb0aee11a2281c0011366119c65480c91aa111a602d8123012e36540428d5515fa10965578148837f00044d98621079e0ef407e82cb01fe3ed42ee83ef00a61aec2f885f7037e11f44d78eab019202340bb864c880325a44a58b2d118906fe4d689a3137a267c30b82d71bc6364207ec0ff098600042ed80530dae1b545248fa70e7a06fc23e8989094a03f20dfc00109861cf47578fa714920fbc1e7857b0ad215dc0df84010aaa123c0938079013e32d2200c1bf00020fbc261873d1d5e292402183bd07961554047848f1ebe387c183437f8f020fba0dfc00109861cf47578a4907de176c36b857b07a215c42b4867908c60dfa07fc621098600047da83ef0bb61b5c2bd83d10ae215a403780ff037e292439e860d1d5e123c04786790f0106fe26180011f6a06fc0008fb50c1600044d983cf077a0b2c03784c31f6a0fbc029848f0cde35442fe85f9019207b42b885770a5a01bc261848f16fa2c3c5b08b93023a145441343919db2384a1bfc781011f00042ed80430ad215dc04743719db2141a0f6c06f079e0f441e28ce3050e2f0a07fc0011f6a07b42fe80ff08f21b3c183ca9f152e09cc55841ed800203fc231847900de130c0f6873d05ef3d4475741ed800203fc26184790c4219ba0dfc6bb0bf619ba07fc0010c42130c5248fb501fe06fc2fb866e837f2a5c1368a9a81ff00047da85fd0be206fc558400186e2130c000806f084a1aec07f860300da350421a8551092103fe00084250d7603fc3df81bf84ea2a5a07fc0ff084a1aec000806f06e2130c3d78053037e2d2457580210b861284202875704e22cbc1838b8f0cae2e3417b85eb03d90bde5118aeb079e0f1417b8b8c83db2d242e184c300ce07b45c686170dbe19cc5c985ff0d7a3f720f6c2eb1f7106fe00081bf04ea2b720dfc37101fe00040298fdb1a4e1e8c13a85130bbe195c57840ff884a1aec000837f171203fc13a8aec81ff0dfc21281bf172a01b43e980fe837f0dfc21286bb06e2130c31d866f06fe2d2c1b884250d762e242ef800107222bb460285d9172e173c5bf806d1a4a180c6af81bf094627c401d80530572090c21a83350a4e1494741835103d90e461bf84250d762e2413a800086ff06fc21286bb06e2130c3d782c30baa1dfc602837f09461e244f6437f884a1754602837109861ebc3bf86bb08022d220dfc37109861ebc0df8b4b0efe03fa0dfc4250d7600041b884c30f5e06fc5c485d50efe39fa0dfc001004201bc21286bb06e2130c0df84910b7a35e469387a300020dc426187af00a603fc144877f16621af465085e10c1106fe21286bb00020dc426187af01fe1dfc5c482751a822bb207fc0ff084a1aec0008b0f162209d42ea8c0515a903fe21286bb00020dc426187af0daa0a1c1368b8915d606fc301877a80030dc426187af0002014c36b86d501fe174435d8b3d0cb62d8c25080fc81ff109407f837f072211a455a41ed824a07b2234c37109861ebc36b86d50baa1dfc60285b70bf62c541378af087230dc426187af07222d2c2ea877f180a100657f826f15b90e4602985df06e216f430487a31a4e1f6426187af156a0b0c2ea877f180a1e221bfc0ff06e2130c3d780530dae0f3c36a83c50ad215dc5c48b4913720b0c2ea877f13da30142db8b0f09462bac2fd811b171a0bec16b8919102211bc214808304d62df44908847165e14f41838503123d03fe07f837f15622a8c01a83c507961004692846900c211bc1c8808b1b7a07cc1c644698802018460285d91a4a180c21a8e450ae215dc70d8ace88030dc425085b9006a188426187af00a61b5c36a84690cde17ec2db85d90b422b5457985a915ce1004218875b0b4a1eb418986248b532bcc03085690aee11bc7048a3b0a1639722d0c0610bca09bc1398b1715f610c47128b0a8a9307cc045443188621002234c65715710dfe07f837100a61b5c36a89b9137a26ac2dc85fb094216dc2ec89c106fe262423485130f461e8469387c10f8e10044da86230b5215244cf826f13460ae46d783350d0515262fd8d2500da0dac21a850f0a4a1a7c4e24469937217942f0899f138a01b43e98ddd19c50dfe25085b90fb21d6c69387ad0f4618242d285e50c4a267c154806d0fa6268a07fc37100a603fc4dc89ab0bbe0dfc4d18469131210c43ec446986e226ac250863b09861ebc02983cf078a28b47eb85ad0bb226344e0854912c226d42a8843500da267c17bc30305ed0dfe1b8863b0c420dfa07fcaa308d203fa2a4c549080111a623483708863349c2184469894216e430b805313ee188c3d1443393ee1e946f644318f46144a07fc03506e2185c31080531692170c2508431161e10cc1238a2d054203fc4f6443380c216b42ec8e41171e0dc45a484a109861ebc2b4857716fa140c274897a886318ec1b8837f89860c1433743718002014c55483710c42) (ReplayFast.packedGroup 6 0x2ecc58c479d874617aa105c3e9052a0ca417a820904160eec77680171a923cea3ccc3c707720d7a3c9c09314011e2605c8f888eff02fc42645c78b8e005c05a8180878717544e942a787860a9a3becc550efa2edc1368c5c8efb0a1c1378ba88ed30e8418983f68ebb0ea47414759872a3cd23a3c31707ed1cf618a8de48ddb0fac0d283a91d391ba614a86828dbf03dc79046c98b0e166c6b68d7e843b08743c646bb852a0c6417f46b587ae1ad2277ccf30fae339c27786d88d6b0e8c1f9468387da3b2a340cf0f1ade0b646b246798b2a108a32ccc5f19460b74605464d818a0b12312c7d50c4a09dc13d82631999189631282651965192e7a18d428be7170c47d43cf879e17ca323c00105891896663826919a5188e12482c6884703dc21145ff814204e22fcc0a1026d17ce00082c68bd73d343e645e18b0e3e3a2ecc54103222f222e7c4d30106172e18e813a8b53158c28545a78002399a2d2c3eb034a3a722d0c6910ab2289a29ec231062632ba29ac4bf0cca12e2293c591018e086a292c5911e09145e21f8bb68a07343c10644ef83121a5c29944d7898e1672234c27b04c6333a231c3ed1e3911862b18cea8867154c6da40eb81d607b2211c3ed19f1102618d8e7a88030e9c1f943cb8aea34721bfc4ef08110dee0188a9086f31f6422780ea86e30dec1bc412d825a33d21aac31d1ab50cee02f8df8860f13bc4e7833b1a550bde5f18bc704f62f5216bcc4918ce09e45da423f98ce2ed40888c0683db170c1aa408f811e32546478443190503fe07f8c2d0a32323207fc5170a2a30ca07ec0fd183e13a461240fd89da13ac63e40d99aa203244d9408f811e32442238c80811f11642208c8480a7185c3c9401b808600047a98eb28003023c554805300020fbc00d84af0d223aba029c0d901fe03f400083ef00360d4c4d982a10bb6014c36b86d50d223abc24e8999051209cc2dc899f1b1610cc4de41bf837e0fba06cc00107de03644d985690aee11dc3ac823f16ba023207fc00101fe3aac23a8ab081ff00041f78691003503f607e800107de006c1a98eb11f6a014c52081ed134e03fc0ec8b2f0d7617cc2fb84750b4e2ce47dd8eab09ce1ba20f6c0fd00020fbc00d83531f6a17744d9804300a611dc3ac823f011a32a40448eab03922c8c02e84e71cb629ba07fc00107de006c1a980ff164611840dfc6911d5503fe00d8eb100020fbc1a98a41134e03f40ec85db00a61b5c36a804f01fe2ce43cc86e90ed6139c3d38eaf04ea12bc56c89991b1627dc59a40ff803600041f783531f6a180413a8ad881fb00041f7801b0d22036400083ef00360d4c5958eab08ee11d44da828916f9006e00080d90036176c76c85690aee141c75584cd1d5d006e3368001003611d423b8ce2803700044d9801b079e0ef42ed8e530cda0b2a06cc00107de0ef41e586cf01b211cc66840d981fa023c06c8b7481fb1b3c00083ef077a0f2c23c8dd51fa1036604786c116f21814367800107de176c1de83cb0cfa0d8c27d8eaf1b061cf4671408f80020fbc4d98043077a0f2c261808f037e036423d8dc109f63544524836303e6022c046805b019204e206cc0ff01fa00047da82d7060e180417b80d903d90c1e16b81bf01fe18141bf800085ef2bb41398b3085af06fc04780010bb615a42bb8d6b06e10b561d58780837f03fc30284c3000226cc2ed86d70daa3aac757873d037e362c56f41bf89860004757873d1d5603fc30289b315be000475785db011e360c07e89b3037e18d45bf41bf8002176c04785351f6a17e42618eaf0e7a03fc07e85dd1366014c0df8d6b03db07b457d827315a907b6137828515b106fe0df8635172d06fe2dd86090c6a1e845b18aed194235f402c8dd281ff023c00080ff08fa2ac207fc08f00020fbc4d98d511d5606fc1e783bd03da05dc07f41ed877a0f2c3488362837f00047558d51011e176c4d983cf077a15dc6b58ed91c2607cc07fc9e90119023e07e800101fe0b5404781bf0d763f2c06c8b88837f00047da8b6316c203642fb8b0304da2b82047c2d5000203fc07e808f16c603641438b02811f06fc261800103da292439e8463011e3aba0f6c00107de0b542ed8c050c0a07b216ac00101fe03f42ed89bb135a036416b41bf81fe00042ed81bf05aa26b416bc6bb180a3f1c4dc42d5837e03fc00082d51f962c0c1418b2285ab135c0dfc0ff01fa00042ed80d916c62cc435d8c051fa62e2207fc0fd00023ed407f80d9137606fc598899904e22e242fb8aec837f0004261873d1d5e29242aa808e81ff107426180011f6a176c36b86d501fe17dc6c581bf091e00044d984c319fa35420dfc0011f6a03fc2fb86cf19c503fe07e80011f6a014c07f82d5037e0bdc5888b0f15aa0b0c2f889d9162a279c65d8d911d4a1d9c51f874703b2132c585849d05ad0bde02980011f6a03fc16a841d01fa130c4d983070be22e2431a82f71aa10c1e0df804f01fa00047da85dd00a609b45758aed15e20b0c14189d508462b644f387671d4a1d1c51d84cb03b2127457382d788f2354216ac3cf078a268c4cf89b90be20bec4de82d70c1a246a0dfc0fd023a046458882c313b103fe302800107de07b47e340fd8002188407e85db01fe06fc16a89a31372130c36b86d504de267c6c5866e85ab06fc00089b30c420f3c1de80fd0596)) (q (ReplayFast.packedGroup 6 0x317c65c8ca309d631dc13f8c53105632844fb87a30f42349c6be8775189a309c3078c3289d732e465185e309d600cc61387750eae35f46268de71866302c173837c89d7387c72c81c903de30cc72d84eb184d27762f1826904e6314c63b8035105635ac72c8ca1194a30cc2748c4d1cb61d940e78d27184e07b41a88bf70572395a30bc43708da324c30b8c5f0bca09a41398c5318ee20ac6b58ca10862329230bc0610b7a32e46af8ca305a2177c1bc860917ee1e8c3d087851a4e1ecc3ba8641184e185c0f78ca118ee0b0c13f8c5293b7018c03380fe93b31a8c198838c93af0c6c68944a9844e08942b184a893ab003c00581c293a700d471748e591ca0f324e8c2c907df0fbc25d43c387d20edc19783311df20f0a4e6c3db1add27261ed874b0e9a33cc38e8ce7039e08324e2c4d11f510d061eb8340934f0eac4d348118b1a2042160c00105810d4e2c883528f3b0f5c3ce49c180023aca3d6c0010f5926fe1038b6e86ff00ac1bf49bd8b7237b24ddc0011d4d26e60008e96936b00047344963863e258a3d4c3ad0f51183e019860e802b165400a4013801e004a221c4851c690cf62218fb080530cf401449b1800239ca2e8c5d11e6d0f3e1de83ce935b18bc51c49ab88da38ca190c30906410e2e1f4838a880700ac20149a787d238b24d1c3e51799267e1df8c68933300046a2499587562c024c8c0011d291c462ac8710931b0004521467b866219ea4c4cf350e9516865ab89b30b41258e0648b4e8c9b0f9c326493984420b6436d491f8b162f4248dcd1118bd24661ed85e107ea043c56049158b0e029a488c3db159102a61ef80a891f70eb478948ef87b6162c10648e58e3a1e342da46bd8a7e23e2332c755060a0fda166c2cd0cca0b12358c6bd0d620d92469c3db194e054a426c2211cc61b6a423c58707e62f443a58753014233cc3a482210b3a037c2618136904f15141c842d38fae1d0c16986da9023133452c47d9927232aa3eaca65174e31741338c4a8f9f06241bb47c7986e1f3c65e47a9835a37f2397c6f11e891c661ef8f408e1f160c11d46bb85fe274c17c46b995660bfa34acf4d19cd1a2e2d08d5116ad1a1619483a906c519de1848f708ce70c445638ae48beb14fc2f8c4c90b3d17762c284c71ae117061f680f7044914c62a0859a802b138c0d88530802700540098f8c8b6b150447c40a787b6029c5908f9e87870a5435d831905f2344c1e182c48afb0ebc0fc450387b6140c6bf451383c61c641f944fd99e6339a1bec37d14b90b0615a82c107a513e6040807b002d12b635481ad1a95101e2f185bd087a1822013c027080d0aa615480b28073025c01c8cfa895733e4254c3b50431125e2d983ab065216d42d6838a885f019c217445d8cee13f434a440f9926302c0898bbe8723160c2cd4353881e033425c42e9833e06a43c4413f8bfa0ba41b8825a811f0c7417e4047808e15d46a88eab07de023c09f8d0102ee0d4c709413f8bb604fc2fa8c83011e2ec422e8d51095a2fc42548c810232116c3f58391027a04d46f58c5888bb07640ee8c211db231c209fc08f1aa212a4256857d0086176c09f8ed90d7215f40008eb3175904fe7558d510aea0fbc3488e12811f354424b8499095212ac25685751d56139c1f783350086176c22e84f90116005c5f981c9027e304c66c8e131d821a2c5f88c87011e321461085b700461774387851289f3017c3e3806118b209cc642445d8afa00042b98e7307223162023cd51093212a4256849d1d5626cc15083ef09f611747188c131aaa011c030805b19022fc46108c2d1806008c0a08093021e02cc36e870088bb3aac27d84f91aa2125c24c84a9095612b42be8575093a139c4d982a107de0cd402185db000217c435c88e51d663f0c5558c130b6e35542ee85fb008e019c09a8b9b08ba2edc5dc8bbd177e2eec2dc86730d09117622e8275193a326c64c8c0918462fd461885c11bda024c01181410dba1ea222ecc5d18b6117441146b9800232045f88bb1190a0a1c144811904ea11746318c7118b23a540328135104517c675584f91aa2125c255857509ce0fbc19a85db0bea1ae46438c8b191a2aac2e086730b6e17742f88c890d0b185c3424391849a354425484ad0aea010c75583ef0bb61f5439783910bea2ec41388c711d4a35a470945f59aa2125c1f785db0bea16dc6b1842c8e5f16343ec804700ba1f1c030805b04d632045f88c2d190a300c631810f06de024c329872f19111f66388808a8fab093424c85750c0a09cc1c887c70116005c6098cd903d23b046384391975a35a41c847c780c231c43dfcd6b072104a60948af88f5f018471f47ad807e39a220bc06904460e1469e415f882e057c3d6827f153d1b8e1cb83f28daf0c640444417882e2ac22e9c39d14e9105e36b86d50c22278a0afc4170f5e2a6c336841702be000454b8269152515ee09386e2882f1b3455843818256373a0afc6cd0f7e25ac0af8d411f820e020afc5d30f8e35043ea815f15ea00dc606831d082d057e0af8b75137211145b044178af615a425e8135082e017c2d6825c8fab15ec2b883c50ad2276c1738065097a097412c85ad06fa105c114800d020d1f1e6a087c68ba7174c60286630f8f2c3c583844316051f0636185068f7f1b3455887af84f61eb60008a928f4b0f6c2c3820f0e3a) (ReplayFast.packedGroup 6 0x274c2ed8eab048e092402f82b70dae3b7c52e406b803a31dc0268003193e11ec4de40438bc60764646401d809a006c6368003193e309c55d8abd00d6317c1548bbf05d6007462980430bb63a4c4e08991145a091c646806500d22fdc158844b181630cc09f810b03960222175c06b18be01341548bbf00060a0464f42a9806e11ec0f98e2e80d7000c64f8d110086006c63685db048e01340018c9f04ea2efc23d831f1b9d01360018c9f157601345df806b191a0aa462989c104ea317a154c003193e0134111c281177d07662f285df18be328c03687d280d701345df8003193e01ac08ac28918ed01ae0018c9f0bc6309c64b804d177e117c00d8c6d15760a0462980431ad232942768e5f04ea30cc62f80691321013664b804d18a604546468003193e178c03585bf04fe31dc6e48003193e178c01b801b18da31346198e751cb211dc093812999260cf46054115809a314c0018c9f08ce09a404dcd4118bd01ae01b801b18da000c64f8437088e11646468c9300c231ba026cc97003631b40018c9f009a111c22c8c8d0712324a026c01b18da0134646838908ce01aa026c01b18da20ac65085db145a2fdc0268037048e0a840018c9f0bc616e430487a30f56168a035c01b18da20ac01b85db049228b47558d510b1a12f43488f9a809b12742528d5108ee324a00dc003193e0454629804d03b232342f1806b0a1e006c64b84470136107a00dc06b0036302c026805b022a314c2ed804308f6360c2a7808a80d7000c64f811518a6010c026801b1816016c035847b02030a14094406b83b2013408a8c530bb6010c00d8c0b00060aa423b8c9305d63abc64f8c8d192e111c2f1806b1866279404dc76b0f4e340c6528d6b06a901ae1248247193e016c55d8abd00d639641f183050da61a241a48adf0c6a282465b81010446026a035c06b06ab0a1463b406b810601aa175c003193e01341548477192607646468c97088e178c00d8c0b022a314c2ed804305d635ac65285bb0c121e846be89e5186639640f4806b8ede01aa154c003009a045462985db00863aac6a882a90f7e0bae3c08248855304546298eab09ce07646468003193e325c223801b1816013402d85db008613d465285bb0da639d4124808b18660cd40e48faa83b301340018c9f0f5e180c035404d809a2efa08ac00304f6327a00dc003193e006c13d8c5281b33504646401b8bb6010c06f83050006327c55d804d177e045402f801b0b4e32342fe80551946036421b8e2114961d9c5fb87b7058626dc65040d99aa2319406c84d1027104560018c9f00d709bc62f404d80060a1c64f400380d631b40018c8d0ae62efc75089f8800701ac636804d1816309c0018c931d5211d45fb8023022a26bc6a88bbf04f2314a08acea917ee024c086849d095e328415487010f6619444db8ca28007193c0358c6d009a302c08a8c2719460bac21b847d08f231145df8c970006076474542eb809a01ac2618c6d181604541758355006e26bc2b58c0d0272303402f85f71722022c1d682e903f10d566058c6d022a130c5df813b088a208a175cc0b18da328c16c8c5f05fa098c4098c53027604e423e80d880d71b2c03540899d16328a035c04d1816309c64b806b177e15cc01b847d0ca6323465180550bd2014c754813117ee0224011809300ba30cc07f81411c91014e6058573191a11f43298ca3192611046f387670f6e014c5fb810f0f26208c32c805f06a9014e6518d0b15ea328432c805280d7325c0268c27003a0764035866b181601bc649840f08b627c4136c04900ea1be46be8d911d16317c6e88ca280d7309c64b81d9003a0134605804900de09b4619806b00d2323462f844905d6103c7448d9085d73aa43288bf71d1e328a136cc27192e076400e804d00de06240fb8c97008e314c031811984ce317a031cc0b009201bc036866b191a03fc20784491c01011e005806f192e302c5478bf70216011c29980ff0fe619ac09a4047951e2b6c20e84651d2219ac75580471aad0136613811900c6016c033806518662efc6468c5f039600744f98c5304da31b43658c9713b6112402687631b1d046608c826b8d96325a094c54918ed046655e8abb0252314c3e28c8d1376317c0218c2704d62efc00e81d9089227fc6368adb151e39c479c8ca117ee0a8415b82b1009a1bec37c87031afa363c07f866b192604644f384a5194602cc1758091020e088c7bf404d951e2fdc0268075023227d24ffc12918a609ac5df8abb137627e61368c5e84d72aec4dd8c5f008611f44f7808b0ba231b41d7822f84d631da094c9f318be37ac636822f192611d413c8bbf006e04a2117c9f318be08bc6f58c6d13f209e472a8bbe93f337ac4fc8c6c93fb1f44651422f9bd631b411789f988fa27da117cdeb13f2325c636822f04f22efc2b98123135e32345fb896308820a9447849f998da15ac4fbc279177d197e32f8ca093eb19ac64949ed93da31da4f9c26318da27bc1338bbe93e31f1464649ef80b6049c6e549ed8da2325a4f1c6c51949278632e8ca0937b0a245df46179972328c2ef8c7704fe314c4158ca10c2e11ec237848118fe323464982bd857a101a30bc27f18a620ac65084371972328c27584771f4e26cc4fb8c9317ee0a843d184a50f5626f2275cc970c0a10dc63f8617191a121c2f1813113ba))))) (q (q (q (ReplayFast.packedGroup 6 0x314c00289f68037006c0028bbf15760074636811702222fdc605803b00ca26d200ec01b000a2efc6f58a8f1816042c5fb401b803e19ac00e8005177e000c63f801b184e00ac63680291816012401687610dfe01d4141845513d900b6636801f13c200145df801b184e000c63f8abb0b863adc64b86c5194a0dfc4e78279094e10fc6298bf7191a00ec03689b48053007c00e8005177e000c63f801b184e00ac74c8c8d087e013c03a86fb1a4e273c020401f800a2efc6498029003e31dc035801b184e000c63f8005177e324c2288029003e31dc13e8c53003a00ac6f58a8f18162fdc0248093094601d437d8703080602c2014cc93177e04742078deb18d9007e0028bbf1bae30cc025800318fe114400e801b184e00ac03a86fb1a4e273c023401d800a2efc00d8c2703ae072c63b8dd7186500160018c7f0036309c0158abb1362314c00e8bf7000a302c049801f1926128c087802918da32e4651802d01660aac32f402d8946172438387b1187a197a014cc0b17ee324c0018c7f09460c1415288e302721c1413b875b18ee00946db844d192d007e0018c7f0056197465084a7055619ac63688e3003e1c1c64687b11356382c651401f8556000c63f84a7005619c4471843b0e0e325c39686c500523292002c01d17ee000c63f8abb1362314c2e4805f0036309c6f587d118da328c0028c931d3219746468ca1094e17cc705843b0f62325c6a786c506fe3292002c2a5000631fc08d800500a900760018c7f157626c462985c900be356c2fb8b9107d20dac00d8c270062007c00e8deb0fa20bb409186491c1e30340428c8d086e12140cf8c971866015c016401f89063d5200ecc0b0062017c649801d003e01566ff8c8c803f30cc028800318fe2aec4d88c530b9217dc5c8836b00be006c613841d087200b464b84850a92007c045402d81fe1e7a00fcabb1362314c00d8c2718ee07e401689e2803b00c40018c7f157626c462985c90bee2e4402f801b184e375c63b8ebb191a10e400f81eb192e00744ef401f8f0a007a016c00318fe10e44e7801d8eae09dc6be8c6d1bce32e4651401b8bee000c55d8abd0036143c016801d177e110c02f8b910066393c64b8d5b07d203fc0a181e50c1e272c1c18017187233e414d856d0ac615bc1e9809f0422171c6f780dc803b00b4649800318fe2aec037802108a20074619804b00aa314c75287ad1d6231dc0328ca503a2103c2e280750df6349c20284a1094632841618bf680ab09f4029c6cd18ed00766eb8c770bee007455f402d803617dc0298bbf00aa11fc235802d192d01561358053177e006c28787bd0bee00b607f8dd7005a2afa029c01b0a1e110c2418e4f192e143407f40478d8e329200dc6cd0bee31dc00d8bbf008e302c0298c93081e00740018c7f08a201240108d5f157e323461981d11c01014e00d8bbf18ee0a0c026c66b18d9011e00d8bbf18ee007466d40418d7e3292016cc77003b2aec55e827d0506314c636803f1ce23ce417283471a0d006e02f80331ab60b4400d850d0286183c21b8471002e04240788c8d0122302c02a8df50841006e02f8d5b05a217dc5c883e9157626c4629803318ee30cc741838d065e005c048801b086e120c2388c93191a015c00e8c0b1bd6007e13b8c6c803b000c63f84210eca1d9c693870b005a131c076401b8066017c2fb8b91065e005c6ad8abb1362314c2218c97000631fc60680f10786036420e843b0a6624ec11888f280072aec0018041003e2efc0238c8d0036327c6ea847d135e325c2808ca5003a317c2fb89b109660cec02f825d1722314c6498c77011614343ae84ad0672110407f893a803b000c00d8c9f1baa325c00f8bbf08fa011c646824d00b217bc2868c3301fe007463689ef0ca6014c32c873103de109c63b876d06de094200ec0030036327c1318c531d4a08ba00dc01b008e323400e8c53009a1dac3d385bf086e178c304404d803a314c00f8bbf003611dc649847b192e10dc0238c8d0bc6000c626833d1866302c307812704f631b200ec003003a3ac4652401d803610dc0238c8d0bc6007c5df847b192e00746198c4d0ed61e9c681401d8bb6007c5df801b086e011c64685e30006010455d8abd028601740f28d550122007462f8085048e09246d681091b260d1c1e98385082e297460582d1148d00760018273003a31da023c01f177e15cc233801b193d007e001804d193e007c6298ea518ee2aec0208047186626e403140478006013464f8dd5192e007c6298ea518ee07740378abb031207f41388c5f0f5a0194023806b850631b2031c27118bd007e0268c9f003e32347508118803f007c001804d193e375464b806f089209e4133827d18da317c63b8deb1bae302c3358c33081e074c031826c809b01340018115003607642398c9704ea317c0358c8d0bc610dc2ed80891db23abc0348c7709ce17b461941d9822a09d462f806b003618140378003091e0a0427d8eaf18a5045600d8003081a0a046298ed902290226044828718d90226001804115760a241408c771322314a035cabb138201361408c528037000c00d8c77003a314c1408269177e0cec62f401d8bb63b6200dc00300820a2413f8273177e314c62f89d30bb63aac0bb82488007000c64f801b18da013400e8c7700d60a2413f8273177e314c62f80371b82) (q (ReplayFast.packedGroup 6 0x391a096c171042e3d6c78483b7017a264c57e8017076a156459d822482570fb455982248253049c1f5858f044a33e40d7856f0efe0154091412781e63c6a091cd371be504762b78054823303cc0778d370a49045e69a8017082a141208ac5190db1043e1ca8e42821736d429786a506d104061ed83a31c4627aa07ec67d09e103b61948b6481d70c445a340dd872a07fa06cc08303f5035e24c8d348167165477140b188d21f6204dcab30459024e51e817d07ca392c159835e81230a3c1ec872e81130a541db832f058e06f44eb406d99e61f5c49c406b809e348405440638816155c2c68171146a010466084df09ba18ac05e84f900bb183424840598c2a1334248405787ce03144eb40558efe351c04f4053862235c2027c58509ad01361ec8d70809704ac14d809e8093005c0c0818501763da2023c3e70431010e1608246808320442ba8da48077084c10a83b50ac608a2018c3d71ae100b6267813c80570f5c2e9402987ca186a013c6690fa9009632b830280431b343be401d847a2a62008c14100a21b72002c05101261b92001c00318fe001464f8011086e10f42278457191a324c5df801d18da35041c4891a803b001464f800318fe004422b8bbf087a32340308453192e10dc015401b88c208a2008c0111942007400d8bbe803b008462f8005193e2aec55e828705120a046368c770062314a00dc0111942008462f801b000a327c0018c7f00be0074629827b04fe31b463b84eb08de12040f98c8d19261e145fb80250c721d5c6058d7d05ce38841be8057186500760088ca10042317c02f801b003a328c0028c9f15762af441582c30baa00d47c38c6d17ee09242d38579056a0a143018c77191a26641b88a4b14ba0bcc6054021800a327c13a826904de2efc629882b18d900760028c9f004231b400e8c5f04ea09a45df882b18a500760108c6d000a327c55d8abd003a00c465c822318a500860028c9f15762af4143826f04f60a145df8c5f18a631dc01a857905dd00460028c9f000631fc0088c6d050e09bc13d8285177e317c6298c7700422fdc33885f313fa302a010cd6b194a017c00d8005193e000c63f8abb157a0afc1778ca30bbe0084646846d08de009c6494021800a327c2ef801b000631fc0108c93090204b464b81c903d213a472d8c328043001464f85df00060af463f40118036000c63f8005193e16f40088c5f04ea09a41398bbf18a631dc27580351ad607cc23784810f0632946468c931816128419e86390eca2fdc69382b91b5e0dfc1a88c268023006c0018c7f000a327c2de801d002200a46298281177e13ac02f81f30f0a12045fb83791925004600d801d000631fc0028c9f0b7a2aec00887d31946177c4c8803b01d62fda00ec005193e31dc30b89bc8023001464f800318fe2aec55e80110016019402f806d18162efc646828918ee3a4c01082b905622fdc09f801d03d900867498243048e0d0c2d685af05c2096c14f83708037000c63f8005193e16f455d8abd00362efc0108287051209d41408c6d18ee317c6298029005a324c0188ca10c121e8c693815d03da12745fb803b057204bc06b89908063175415d8adb048a0034005834d0686389c17085b3053e0dc412c402d806232340028c9f050e31b4014800318fe00842de8379080e2fdc3d1802d1a4e1f2c6504031800a327c1448c77050e31b4014828118a609d462f800318fe16f455d8abd14060afc1bc8bf6805b001464f82810586314a014c0050086327a00dc029191a006c62f8005193e000c63f803118a609ec13f8c6d18ee2bd45fb8041192e07cc71c87310059010600d8c5f000a327c0188c5304fe31dc19d8c2704f631b465c8ca3005232342f1800318fe1dd43ab8d7d189a379c619857b181500c60148c8d0036317c02f8005193e000c01a803118da0a140808c77192e35ac73a833b01fe142407e853312d900c66328035000631fc57a878702622fdc016cc0b0c72324a015c27b020200d462940298036026a00fc32f1e05006e0028c9f000631fc2f2801b18a600d4139826f18ee31b46b5882b194a328400f8c8d00c20e240458c9303e6009e2188c96803f000c63f801b18a6001464f826f18da20ac650801f17ee07b43ab8d7d006a09cc63b8e75186617946268c971b9e38e40988128803f006c6298005193e09cc63b826f18da000c63f801f070204ac64689dd192d007e0028c9f195204ac1378c6c803700141348c9e800b001462f801b18a61b341328c768037007c64b86d1003500765fe8ca28037006c5df801f192e3a1c6198027184e05040018c7f0056007463b81cd060e278a013c01b177e007c64b8e871866121400e800518be3a940f88c77071e0dbc1d38850803f006c5df8dcd191a3afc00e800518be000c63f85390052309c7528eb1003e329428785330b8a13a46c7805d0286183c3b28ef91a4e009a014c6bf003a000c63f802918ee32942e28d1f0a1e00b2014c01b177e3734646801d000a317c0018c7f1ad600a2013c02717ed00b600d8bbf000a317c6e68c8d003a000c63f801f184e1afc014cca5197e273a00fcc77000a317c00d8bbf1b9a32342f78ebf0ba20f8c00e800318fe2af47588ca509d217b461983c913963944518401d80362efc0018c7f086e1b2c64b843b1c22323200dc05300c6001600f804d0036) (ReplayFast.packedGroup 6 0x136c2ca8207002a153401f8db50d2e040419d403f89b615342ca8207002a00fc1f6831b19f20a942968f4b019e04062c682b9056d033e26a8ccb0d6619bc31d8d66807f00542a684db0b2a081c0af81010b1a18d415c857f093229c41da83c1056e37147968415019e0d34282803f05990ade2a686a5056d0d3620a80cf097500c60188349899225aa018c015195a0c5c6b8803107b6222a1a3c63507820ed433486110672188a085c1a70b2a042a132c4c704c90cee66586d906761f7a080c4db0a9a3ccc0808ccb10520d1c1ed83490e321fa43f68397098a1bf41f943498fce205c2a3839d04750d1e3fb87e307460f5c2a3823a8203332c08084c90b3a1e343ca871d0eaa0d1c5a183db1ae20c44491434790721ad44454101999634241a384c71eee224c42b8935062204021a3c59d1ae21e34188871d108a22044f5890a867f2d0c465433d834e154c6da82eb0da613842eb84b686771d242ce84d712c90ce606789d0861f10442464307860e0c3c21e8516861f321422b8bb0860f31e463d844b175d0bd61f38017009205b410d42f3895a35043d442ef9046150c41740ed875603b200ac01510650bae2b28e8085cb18ec6b242e186520e4a161c6370c5e16da160c58310690afe24c8d36857b000460a409b87da026a15dc58313010ae630e89ac856f136c34380b3056b104c7d142b38992131c4b042b18aee3ef40af42ab8ace027a152cd411d723462128c317107d06860d6875c80a70f5c029409787ae1b8a043c1ab0341012605d8250802b025c00a8ced07ce021c2c789c30e82265c2a68ceb00920a94154c58512ed0a96152886905560aa427742ab8e961e2c35a804f127d0aa6033842b00c213545cf831b1251021e00a809719da08147ba82a9010e14e478780e510d2063c494899512b1021e00a8097055234a46768f7510d225dc26384d70e421e2c3ca80df19e613bc3aa8ce7010e07543a342a999da21a411b8f750b3a09be3ca8755047f1ad44a34087991e19b411f8061010d025e04b8014846f131c4bb409799da08dc2a9897719da0f9c10b8f7504b2131c26b87210f161e5406f8cf309de1d546738189128e0f5c1f9839504de07f40308d93012e005a152c0e50ce61c841eb8289898e250201cc4c710bd005600a88d100723c9c1f382a5019634a4109803f05120a14154428999da0f9c14282888553213c4a488270f2a1d54486831119ca24ca152cced007209ec79382a9054a1d4c3a4804f12e50a9643482a512590aa6676827b1e4e0aa442f88270f2a1d541528922855333b401c8f7509ae1e543aa827b1e4e21a41528917073a1d1a152c31119ca2562144cf7505120aa44bd428987ae0a24152886285530f5c26384d71ae21e5418887550d6a2122152c3a3053f151411d428987ae131c26b8d710f2a0c443aa86b510950a1614a831b058909f61e08d311b2509ee2ca83ed19f208a40d88ab2802b33b411b80151196131c2c288bd04f30f5c18b8d7084ef131c4644015846e33b479380150d2e09dc18b86d90fbe1f843a48755009e20fc49742778d2e0f5c1d08db907e509d626d858d0e2106860d0801684e710ac244426f834205840fc42379a5205bc66c8eff0176005c0d580478aa615f201cc3e70b1e1534023803919d5025e05d809f0ace011a00ac55304b23c7c0d38d4b002a36d40338565002e025c023411f95ca039408f4145828a0be20adc3d707ea1d2c3eb86d919e6339c3a6873f02b619fc11b834084a3032c00b415b8fae1b6c2f3869b032a09442d5815b0ddd09461ee87d70db6179c679869b13160dcc0ca833f046b08d411b82508337066c136c715001107be26f81ee84d70eac741426780e20e940f042658dee2b92131c3ed052a0f9c12c801b02562acc57e8d7719f1006e0ce8161003509761ef820e82eb05d40fc425b825615b40b08bfa84b30f9c7b342518dd61d12127c6d51ab108261f682070c6a0f8c14a831b141a102453f83cf019e282410486b880b3102c2aa805884870c6c14a83e707da081c5068a7f16d6282417f86b901f603e41218208849b2ba41f2832907563bdc0da8013159609265598e6a848b0c5402642438ad2268a08dc7a51232043408d872082430394038830f024108f679a878a845f1f5c31340898ef60222111c24f07360c346634145828a01a40e14211840633cc3eb83730e8507ce14a83e905ea2dec53f83cf04aa1dea0f7c1691b4907b62c5891f1d9e33720f4c58d0f12105466040d98aae03620bdc6911c5502ce35286a10b6d00e6108817b039600e44cd8067016507762ca8f2d045907665e08bcb063e26ca0ebc40b00b1033605e80cd002d074610b83b51e39057610b8f09076e0ed405f80b502b9018e2668062823b149406385911eb6058408e409d82de336477f877f035601dc0fb403b80763c7c0b68161026102662ca89c309b6163c102809d19ee33ac28282150d1a0ed41de841108ba08a404c8f2c813b165426d816902f6072c04e8f2d002e10ac05941cb8b2a136c2c78205044e33e42558f2d078a38620dec3e71dc100ee0d38f1d1e3e00ec1df83b501e633ac7b9877e830b069c2a9816f0af9059e27181b102ce30420c0c19f03521dfa0aec99302622bf4112413f826212a208ec219076a04c411284ab0346047457e413181e6391a097cf21024e))) (q (q (ReplayFast.packedGroup 6 0x7c00a8ef10b0a16743ca87550801007e00f8595084600ba10fc31507b2177200fc869003e161410f82b9047e167215cc21f003e00543ca8755100a1cf445a421f803e161410f83390b39087e00f8015005e1e2c3ca8cf30eaa087c19e82b90e7a23b215cc6a919ce062413582b8867b33cc77883f307ea0e541828f350679095e3eb8cf319ce21340c48b32847f131c401421387d236320eac25705f9007e00f88d080af0c7410283e7052a03144ca864d02023b5c109402b81e203d400b401f83aa00bc00f8057104e26046df89470056256202bc78b19e6087c4ac401f8d52015c413801f130102260008088803f0c746df801f0e9608fa02bc78b0f2a33cc3aa8ce70442062406f826b00ae0ae60e2840080af0fa418e820507ce0a540628057049e040435d401f87d2163c67987d71e8621341dc829b04a634dc00f821a83ab00bc1a381d511a108f61d38d7e83ab16140ea859b0642229a0eac78b0f1a1e54679871d0eaa087c67382b910fe0fcc0ea8891072a0c7411e43498756046a190c3db06920c841f9871b03aa13f21a3c02f11a20d1c45383db0ba625621a3c585068e166c453834916261c6a1a4cce907b60c840ed83f2868f2c4c3c5433f87b221c211ec585047a166a19ec805043e208219dc4c70fdd0ce62638832866313144b542418c6629ea10ec69302fe09020e6c1cd043901266c980488087175402143218b0e272215ec35705790ac62b882b0859f14ec1c84093878e024a15ac01513050aa602d82ce84170fa424b41d387b20c820e7c3ed0d71046e1f1820a81330f6c340402f92ee0aa4262896b12ee154443480990552234430a811b125200bc1eb83db128e36fc453402f89ce080c2c2850f0d02174c4ac86a905aa251c1d186b5146e1a543a5874f0ea618fc31e818d0316074c0e78cf30fae088436c80e705b61d0c33a869f0f921d7c37084d907fe08e439a849f005d046e49489810596209a04cc9770552131c41985850552154408d817901320ad208dc869114e130c2c2871907b618542a88929128e19dc6b180ed1206256418f83e3073a234c51b89810c76046c33784290ef5046e26d831f0b2a3b8c29681b1036e3d2c77c811a85f715144c042a992520aa4434859d05971e543aa82aa85730f6c67481cd07e5007e00f877e856f16142c18860856b21a44a38981053f0e8c1eb829e856724a4453867712050aae1868a1c854f0c246f242699e5a08a20e5c58f0b2a072c05f84aa82f316540b38179017e02d40988f2d044d05e62ca816702f204fc796813104d105e61f28179042509a667c83c1055612aa06ac6b70d9e14ca044c2950111006600c80d5077506e60dc877c84a323ec5af41bb9aa226741634113982e044c5ea408984a6022415383d281ab188406a40898662095404441b99ec635ea0a9c5630a4504865e58d5f091d046e165866f05323eda00fc1b3003d02c60588cb1199209a466b41018596175416240eb84a606ec6fe4049802e012404f40cf890e00dc2474015802a20ca018c6930569005608084db006200543488d630a9a033c0758a0d0636282408d86351f4626b420485b70962182c337411b9996054c45340eb820200c434880cf0a9a136c00a80eb04ea38ac709814b0242161c1ed811b0ffa2b22090c1b91f2621e44428839099204820dcc25103721672075c015019e332c159811b119603ac45c42b399960adc128c3391109033e080854d00620f8c00a8595019e094414a83ed063609ec67c8ad71cde10444ce40cf8b2a081c2a6869109b638ac709858d1f461ddc0af84f70572033a128c33b199603b412882b682a7046c0a9878d0e3a0cfa0a9c5870236135c464410182020acc01883e3002a054c14a8209141a0c6c6ce859307da0a541f1820714fe2834504831b05f6082417f8ad70ef617dc301860101f218b424d8595056209ec1148bf90a420c1c246896a82a704041ed8153062e0fd20a9c33b0c6a161c3a98749130216743a6871d02a6161c66e80a10ea61d243a587d70676130c2cd86d90a7221a434b81a71e220bac25e433b87b60cec1fa831112510cee3a6871d168625da19cc78b19e62b9443c42518f2a1d54128888c859b131c44e42b789ae22720dcc4c9112900c6018883282070c441fa40318062005408182b7114e251c26384c303720b344bb41b98aa2260473289770e361c7430a86350fae1d3436c80971afe1a5c4ac8395074606e44348f1106790b3631a8595040e154426d8a2b0816163415c8f150d0d0ade45382b38b0e046c4684103928e00c4080858700d616743c6871d19d239940a589811cc225da080c015114d00c60188832807f161c08d4031869200c42a68015007e040c08082a50a9a16743c58cf30fae0acc57284ef1a8224a418d884c856716743ca87550f1a1c742a688c70566151c6748d7f1076052c45e8395072e21ac46141038a9a136c08182a58b0e229a081cd670b3a18ec3c58cf30fae1b6434b81030e4213bc4d48ce715ca037c6a0852918b60dd44ac8d151251040e2ce878d0e3a359c31d82b307b62d0c66e8d7101420c145418103054a232a159c27910e50a9618d863506720a5467e83471e723b4416441018cda0c5c633403f82be081c2ca803109b600fc26182b30b1a18d415c834d0afe033e24c8f2d0a9a0adc6e2403f8062) (ReplayFast.packedGroup 6 0x39dc4b1402f805e24a20a3cc1302d6051c70942e588263472156c1af18250a3e452853b1145050e1ec8309055900be0178143051e229c1ed837f07ee1b6434b83c482f3138c0984143805e050c453802904f9050e0bc802f028609f602b88688287161c1f180c90c6a0c7c26889e9077a12ec5868381027204f41e0827d01e608a40a18147011638c46d2861510da0b9467e43bd87c618d418f89e907020f0414b826886ff154c1bf4179805e05e41de828f9a0a3bfc05f80b5051d0ef61e9890286ff0dfc0b983bc87a700bc0bc82a70612229c3a587d70db21a5c48883c3029614e41de83c593063b341d785a512b10ef61bf81a700fa07da0bcc02f077a05e41f289c30c36015c42080571eea0a9c3a987490b362f6c43243bd914e0ef402b88410cee217a1dec90310d20a9c3a987490b6a23e44c185470779076e2c38d65146e1b6c0ed86f4844f37dc6cd4185878a240a065c30d07361e5a017c929128e089c0178185075e032c15a87fb07b60f4c36c83f78fc21d541f7c30d07e90f4e34b869d0b4a2082113c02f030a0ebc06583d30569032e0b78eff1422032c05d856315fa089c77e81f487a70fbc66583af07a61a443458a9d0d2e08dc3c843ef86220ebc1e98691149a25ac453853f07850f4e1888cad07a614ec3e183c30d2e1a742d2889087a722ac1ed81030e961f5c36c8ecd0d2e16944ae4185906606144a343c59e46229a0c2c02f075e06144c183c507a60f9410b8d051eea158c67f83ef11da1a747bd879087df0c441ec82a7048a35bc3a584c70a761f5c766895087a70c4443f8ccb020635c43a584c70fae3b3436c86970b4a254a1e2c3af1a2e21fc081874b0fae3b3436c86970b4a23b4081874d0e3a3c8c68b88a6830b16540d3818510fe040c3a587d70db21a5c6e38cad114e1c7c481433d8d223812017c869067a00ba1e1c58713990cf64a380ed130624a416582cf0b6a26044e188a6805f20cc4948057128e0c4419e82cb0a820b3c1dd85b5078633943a78717005d0f0e448894d1442257219ec31113060ad41e187950eaa339419e43c387760ef6413898102f625aa1ddc5470be10e9626880c90c6a0fbc4b140db827604cc26880da873f13440638138873b134c751439389a63e5a08bc58d022d0ba617483730f110e462688f6e857b36bc15e438f833e3cfa0e5c11903950e261db8be8870b0edc0a4400f801e002c0e3438380fe01e400b4381818229421bfcf1f19b204c2147cafd0aca158c1148227077e03cc212813081570f8414782a70e9608442c483e10e961d34679871d0442339c66e820d00a202ac051819a86fb134c09d43799d3607d21bacd7501b634d459f4373865e0594774432d89a20fac0938225065a04e21afc4c302690cb60d78788864f091c6d842dd85461d0a15ec24b1df612fa0cdc14f03350abe2fc820e851b0a3c1538737055d042e0858f1e85170f1c19686ba84af26241f942339a6a07da117c3eb161104fe18c8295057901260628131027e068c024414182da0852056c319052a344c1628f3d026502960d3855303f901d61898f70802308bc12b4009861a0f6c1fa806d0e961d343a8835f11de33cc3eb8733014a02b467382210db61b640a08051002218fc31e82db05ba1bac00486f90de2084433a8745064e08cc1d0828d0516181c03a42bd8dbe0af21b8c077002d0dbe0b18173002d09a62ca826883e70f8c0f9406d8e361c740368b1886af0d5c2164369934a1c6c3ac89a086c31dfc10c409186120e5c191809086bf162c66e4357885e17ec6a082fc86ab21bc5968854868f150434e83470abe1f0a1a3cecd03260d1a02bc05712ed0d363ca87550d6904a614d80168247049c09480ef1336048c69b83b7017e1dfc7068ee8867b0a9c476433b8d9e1b345eb42bd87da0cea137c3e3052a191c4df405780ae013c3ca8755074e1d1a0d9c995063606ca02bc05704de0af42c285410b361e543aa824310190af62c2826f0a82166c3ca875500ae0af412185850a821f0c34e88e8857b09bc2c285410b361e543aa824300ae09bc15e85850a8217642c2859b0f2a1d541a683a707ee0c1445a833d11b50af62c285410b361e543aa887f080109be00f898284870c4c6f2405784de161400f89830a821f0c34e8057104216142a087c30d3a176418f82bd069a245c12188c2857b16142a0859b0f2a1d546b2863b0bb20aac1aa4057930616142a085d900ae16142cd87950eaa0aac4028815040e265202bc3290b0a260c2a0859b0f2a1d543e186970bb20c7c1ab80570756303c15588b9142a06bc09882bc86af0c7c2c2859b0f2a1d546b2863b069a0d561d38d7f110a1ba443c434d8b0a0b2c2cd426f803e260c2c2854104de166a017c193005d0d263c587d71d9a20821a3c69d0a3d0cf607b82bc86431f5c19042bd87d633e4112856305790cee07b8e070b810c86766888c857b049c09481af0efe1e6c099803304290ae653f8a08847f26540d9c3d10691007e00f897681d71aa41f4820507ca0eac10583291ac609ac0758d870b6e06cc4d38dd91c9a005c1b0829b057907361ed85870642166c11d81cd179108f62cd87950eaa08f20f0c74b080101c61ec85d2805f01c41cf81e0803f00bc00f833b003e00bc2c2823f048a1fba017c01f067200bc2c28245047f007c00a8902805f)) (q (ReplayFast.packedGroup 6 0x10b469285ad048e2f5a042c33501a239ac35b86c30d9e059c4c18ae907da03fc4d9833b06ce01a43e380850502338466f851d187502165f28ba50a3a2f7a039c6cf0922123c4d98d250675004e19a80d100160f94691833501a2002c5748209006e198c32b86690cda09340b3801300e61b4c155832680e72ba4347832680272ba41e08e6b049a059c1f286c10aba004c7c680730916054c6e1809a80e70fb410389b3081a2adc1818a7f0c3e3b9201bc00b07ca0cd40688209006e184430586cd0c9e1afc4cf8aa4806f0cd4068800b049a059c4c18ae9006e0e5436786c30d6e021404680730a7615044324073866a0344126816713060824058815f06ae033c076811317ba26cc17b80730fdd033e57483e50412105c17886310cdd02c624784911a4a26cc5e7408d866a03440b38983099a033c19a80d102ce13341ab84c3049a260c574859107ca08242cf87950eaa1d1c0898bdd136612c420c80b1011a16b45454113903a0d1c3f5408d8436077c0a58192810b0fb40468f65010a34b4266822d03aa017c17e856d077a2aac50440ed97c2044c5ce4037866a0344005824d02ce260c5748209078200dc5e58d25024a13342ae80cf070100de1f28d2280170cd4068820900160ca41d580370c221acc327865b0cce19a435f826b084e06bc30f81cf0716380c33d85651ddd00de19a80d1001603b419483ab036a082c21a820907da00dc33686631d862eb46d882e7136603fe0a98cf8806f260c07f8037024b36c44d9848b0aba033c5ec40ff9306133411580cf8a82078a01bc08d010a033c360842080170cd4068820907da002c30586cd0c9e19a435f84271529002e19a80d1041206e401b898307da002c336866305060a1c53180d309762c344d98cf905ce1f52005c33501a20fb43be800b01fe1b3c35b8d4d000616b412382d70a76150434e885281ff1df40a28db11cfa2a2a005c77d1a4a0fb4103800b13aa097c11282290b5a18041768571000603fc09286cf131a0b5a143c225045236a4586428393aa08a4586803d02a500de1f6808d1dea37a47b284cd045204ac2b1856f006d08ae266855d06b906e619a80d107da081c2ca827b19f206e433686690cc60b9c171822b175a26343ea422b85523ad20dcc33501a2165411583ed045209ec6b184370372349412f8d3f056216b4141808d099a0f12141c33501a20fb42ca8229045606e469f800319f20bb413d8209040e10c409286cf131a0b5c41283171755049619a8db113662a841838359084a0a0c0928ba285070a0c1438c74886f1844305864f053a2a52218c5511e5d0bc61f6820701f203ec1788f7e849b0ca41f6820707ca0934217cd87134d07761f68e07044905161f68cf9044a165470383b9028906de01a8be6836303dc1f68dab036e06c40ee82c98f120b221e0c3e501f203ec56583c0884f0f1c1dc842688530f1c1dc8ed4884f17345524125976e2ef40928bae884b31ac6308ad3183910867b18b82883f3b5476e441d873621420f1c53b0a7e216a0efcb8b0fca1fc41ec870e83271e3c38b81df03c6064c039881c882f03e407d824706cd104e0a9822c85730fb41038295141a0f8c15c86e8825304a46fd403980721fba0eac64503a9103e1e38de08703199c32a8bd91c3e0bf21aec4cd0cce02345ec433d877a28220a2c9d51dba0f1c0a242ef899223c478c8894859712640ee4037806e12e2164c29b1c790b0e26d8d3282cf0fb40b38ae9156639ac0ee42ab8b6216b435542999dce0d9214bc56d02fe10542854251965a2572111c3471185034643480b3125200bc06887cd19e61d2c15540d18446270c20180d084470fdc068c2cb0a6102ce4c180b3125200bc4bb8585003e0ebc0e488d104ca0a640688015063e23ec128822304060022111c2231119034614c801f01a2090414b42998b0a099400f809d106509061d786910d1605dc30a808309a6036454e852b1f3103462c282650ff219dc40640b3930603446b182c91252090466c827501660a5e0e48981114e02ac481424181a224a4017829705320cf40a588a712220c2448140d181a22ba42c88dbf07ca0b2449482bb048214e414c8cd9075e02740b7821b014202f404381fb00de13e4403811f05dd0a6615d824105f621a2068cdbf01a20ad2120c59b0f2a1d54153890281670f8c15a863513d2032418f83810482364c268829903560d7405982c28133166c3ca8755054e026443e440789a2032418f802d06fd0d761bf82b4859300bc46840d1818e0f9429384d10c6a27a418f824106fe0b2414c80d10aa218541ae80b30da5101615388b08807161c43c429787c60ad44f480c9063e134414b81391db604f219fc33f061222c219fcd6f07860cfa200c5e1114d0fde2c188d480470144011402d810600b21e9c54309921662161c5531e220bac6a584bd08520b0a0c0c32907ca05bc77f818106f100162c3878b0f1a33cc38e8ce704420014674419b8c2a0e4a002ccdd02ae053c002409d8aa602720b4ccf31316339c1108bd10a0606540b4402387c23e7c051820d0046066a0b4c0230009048e091811902d208945ff8134878b154406743c1953238ea1dec61314bd09660bd8894837b2044562856f15a101260de89c704b205842b3804883d303cc07789931a6a07a4098402f805e251a1bfc0c90c6a) (ReplayFast.packedGroup 6 0x2acc00b8129053601fa013c5390ab6009c3658db1175a26cc6928306804f20a41778026810b002c1f683af040e1b040ff81fd02c605cc1ad834b03462acc00b8cf905361f7203fc6570cd20414181407986ca00d41238e7105561b4a013c24511e9002e013833501a201fc18c823f00fe009c19a80d100160a541f189e9003e010c03c407f804e0cd406881b30086009c00a807e8087015c01383e3066a034414a800b063627a411f82b5002a15040e08043032230bc36783a71855010e013833501a20a5402b83e313d20ad418d823f0016088a013c02700860214272800b00ae20ec1d58329066a03441f48b290e36218c42189a5107102160138057003e01fe005807986aa20ea021c027003e015c15b886d066a0344013801f0016015c2cd878b0fae20ec5e486d903121a5c1358354807b185426686d30d46263c19e866e804f21a419a80d1004e15042a2803d1386010c483898507b203ac2e9895c807b009c2a385450a8214e419a80d110fe010c0e685d3007a09644c1403d912e223c01e88a88087002c2a085450a8e2354463817b11ad00f630a83ab00423912013c043066a034403f89c3004e160c01e890701d60f644c283a70bd5009e19a80d1008601fc260859b0f863c3c5e487950d2e037c0c487551cd62b2c03c8243004d01fe0e6887f0ba622441f4832907562ca40f0407987d2094c17040438016010c4e183f7001622d4039c3d900e30c4c6b74043801621e4201823c807b160c483807112b900c614d80f1093202e404f4029899e35ca013c8ed031e210a010c20b0d1e1a244d3829d0c56282430f400b866a0344005802100520c6c15c801f040e26541f182950d220fb401880f901f6009c4c682c5007a265c1b3403d9b3205fc4ea803d045215b42d4402781f603e401389971f19009e1f182951f2a21ec0134031840e26540394029866a03441048020804f0f8c14a83ed040e01cc07c80fb15663dfc60980010c51008613e800b066a034434883ed040e008402183ab005200c43c182e705c626340134031866a03441f68225066a034400583ed0d22008418e8043075600a403f8e5914c601e40a381c300d200c44d9802680631634284817d006101e6005833501a2008436780438d220fb404280430652082c0da8079002e2acc1128cf9053619b433180ed0cd20b5469f802480871a4404283ed005201fc5598042810b163426f816b028e033c285404387da08941f686910052298c02189b3019e2adc0a3801700d20092021ca6307da0c74014858d138600c60698cf90ade14d2010c33501a2002c2c6869107da081c04283ab004203dc04580b10086304c11681290ada15c40ea86cf0a0e00c41a2834f053a1adc6cb4043840e0fb434883ab01ee022c05884d10086270c7038a6317a60f2406d4021810a0eac005833501a21a441f6802100522acc36781468053163420a817f1a5e142c4ea8d1a80430cd406883ed044a0cd4068800b0d2202141d5802907da39640468147025201a4010408d8d9e0212014c58d082a05fc6978028810b0cd4068800b0b1a1a441f68207010a03dc4e1808b011a023c04d822d0ada03fc0188fa31986102c55b82ff17de18ec5048a7f07aa193c0898bd9024a14fc4334125883a28da089cbd90a82151c0ed889881ff0cd4068800b010a03dc1f68691011a023c04d8c1302520754116856d09a203b4318862b05163d1a076c56f02a633545ad409b866a0344005808507da1a4407b808d011e022c70383b9084e30fc0948bff00d22f2a042c69107da0214194820b055a01e45598cf90ada04ac1f68e0d0536126479482f90c860e1c33d862b0716195417240798b1a10540bf80790a16024e26e862a810b163434883ed010a05f4574809307820d9470389b3013502162c6869107da03b40428c1304520a5c09540858b1a0fb44ea8a63010a034c1e383b9156e38ec38689b319f63bac25f40ed8a9a0b0c13d40cf936613ec1b240c39a1a1e32021c58d06860d4402189b30796142a058c58d082a05fc4ea809b9d1a142a047c0f706520ab40da82c9002d02362c6841502fe087421480790a16137435d408b8a9a0b0c0d8408583ba2acc26f816b053101fe34883ed040e16542a6817b028e057c55982cb1aa501e620a817f1c063b1a039c29503b9002e005827c806f0c4c1fa402987da275411240138e56385a005c00b00520cd4068831d01ee08241f68037002601cc1d586c317de0f1c1dc81b71cea1702039c31d00e6022c0c18f0d1b4501ce268831d018604e2009c0370016134419a80d1063a03dc1f6861500fe01e40d8801307562fbc09486cf00e6023c33784ff090e12d409c4073866a034436186cf0c8a0ef414e86b70665004e19a80d1001600dc03f81b10c2a00a4268831d01ee08241f68073010a004c369868317de1a9c32183bd1431021619a80d1001600dc039807f0362185401484d1063a03dc104867d0d1e1a241238a09011e1a0c27f8799090e052c1fc886d195a166c3c6887f0e3a1de410684f3115501ce01484d1063a03dc10483ed0d82004c1968bee806f0cd4068800b01ee13442e54013878e0ee455b841f0e1a26cc209400b866a0344104800b07ca059c01b866d0cd2198c009886d1a461b3c19a80d1049a2ba40b383ed00e6057c046808501f203ec1718f80811b)))) (q (q (ReplayFast.packedGroup 6 0x1d540018833038a013c081891c813b20cc11b853b0b06165c3c587d71d9a256467f81a507d63c841d68563150e0edc313838c811f00ec23189830a76160c047883280e733fc0d283ad00e6158c0b68f5d0429023e00181c5062e35ba02dc3ad1ead006e01d805f0b22006c04e8f1f1e3a3d241da8219019a016c03381a7011d027602f803b130614ec00d8583000607144198d6f062a0c4446d408f81aa029200dcf5b003606741248afc80370fb4095822902c2006c2b6838480e733fc0d2825a8077017c01d808f1202015446c807311d2015401783d70195023e02f803b130601cc02a802f011e256418483d70109023e02a892880e7015467f812707d60eb42b18b09076e0cbc1b040558846170407b85630ade068c0ce877f00aa050400b405f811e017c039891511fd01ce02f8073105d023e451805f914e160c039805f02b20e84281405f8006017c48a88e0810f0f6c100878b0f1a1e543eb871d0eaa1b641078d7f1bca0db416e404b87d6012a039c09d011e021c0398201124a3c8406f88ff054e1d2c3a68739075a074a04ec08f010e01cc04e802f012a0e5c4aa40959e3a0efc0d38f1f0b0e140c364814b0a723c0c04a81f6813b00bc100809d12b62414048892a813b255404dcecd19de025a047c0731145021e039800308c600d42e080f70dbe06240d1819d011e000c0438943013a256c4bc809b120902762c38003013a23e42ce8539098604d4050818701ba2f4204ec78b0f1a1f5c38e8ecd19ba23ac057895081370e5c4d040878b0e021a047c889111e22a4191839906ed01ce039808f114d025603e8130811f00bc046ce650e3a1d341ef808b87420fca039c07308c61b7c07b8035011601fc732871d0e9a025c4ab408b87b6160c29d82cf1ade1e34182871d1f2204ca043c789026a04cc26183051f1d01ce2e0819d0346118c36f80f7006a01cc3c484d1026902161cb879680ff000c4a24073914a227c29d831d0276130c2cb83210f15017e0018818809706940fe8b0900fa0cbc0974025865e04c2010c4c51191000e0128021066a000c017800b1f06345c20140258096008419a800b000602cc0178929004a16845f5404b80420cd400180b3005e24a4005804b0b4222ca025c2cf0f2a1d54202402180160084582807f00420cd400180b30016017c042880b00e6012a042c335000602cc02f853b0a7e00844948907101e23d42728265165a2884473405f801600840b783e5000624a41d78c19179206244078eff06f202d405f805f06560dc2010c00b004216846564021804201fe0018929004a0cd400180b312520a9c3a5807999e61f5c023c11519cd00962cd87950eaa0a9a010c3350006002c05980210a761684483402180060264494400f854e1cdc0a1400380161684001800b00420f940b78047075e01fc1fb8025013a0c7403c859b0a72003c0fc40798f161f5c4618ecd11ad009600180470016008403c80251306021416788d4810b01fc3ca87550f161f5c39e8ecd1001009603c8003008e002c01083f7004a201413b824480f3000c45a8047801600840b783e5008e3bfc68280b5017e16041d7805f00ee2a6474d405f83fe07d429c8f8a808f00840058b050016008403f80471306017c03c853b04a101e61ec859b1ade0c541a440258aa601fc1d78cd902de0f9457485911c76086c1df83c7019a06ac7be81fb004a2fba023c8330042017c005816f0e7a1d2c6798ce70312011a02fc021001601a402f898300fe01e45e4819911d1017e005802100fe23a4005802102de33641d7807f0aa60f940428ae90b2238ec10d83bf078e02f406680871efa07ec6d1802580be0092042c08b010a23f2045c78b0f2a0e6c3328010810b013c406407f82de0f94102832907d210bc342407387520602034c583120d012e29d8b2d11d5001601f8587000a166a01ec587007e05a2010c903004232b403940218042000c4684021914e26040348539195a0b44005853b0a86022c0108971009602144a64021863a002c1d783e10106211c03f808d00420da44be40218416008401e408d8736257a03fc0830c2a0e4c1ce831d075e3364025842b00fe3abc69286248117002c168883100962084042c16901031d2c121407f80623cbc00b40798a7623fa034c8a7007e000c4588003122a21da025c6a90341009e0cc8694801f003c71d83bf0656003c0e38e3b1efa01a46f840038016000c01a83af0b82068c0ce86df07da03dc01381ff02e60c7409440278016000c01a83af0b821b7c1f680f703ce0c7470383b9004d00d62e081a3033a108c2b786df01ee0fb403e8afd009604a2013ce07081e04ca001c3ed0016000c68b8eff02de34142b18cf91b760ebc74f40038016000c19481a50dda0ea46cf8cff1e4215b407c836f03f207d40a4812b006a1ac2001c00b004e020403f83ed1e3a0ebc00180788103058c0b980848007002c1f68f1d0b4201fc01383af0d1e1afc75e80810006058c042c1e50255000e00583ed1e3a260c1d7802700fe168435f868f1d7a020435680030d1228240fc8799033a073c559866d0606025469280850a2a321413f8c70810b31cc13f8c94810302047ce8c73192a09fc624407f804e002c1f681eb044a002c0f8855b075e2f143608364804f002c1f683af0b4232b4042802703fe07f40b181730346) (q (ReplayFast.packedGroup 6 0x33cc04040179c7a00dc00b84c300ee35c41828132806f38f41b88134804316141324005806e0084022800501be0884679874b1afe00fc01d80030742202201bc045004200dc0024045802622c401d80210b0e004c022874d0e3a3c2c4014045802600ec00187690e7a1ffa01dc021000a00ec02280df044233cc3a587290e46240c1ed83f51afe161c38e8cdd19d2080400189a5054624fc19b83b2808b037c11083db008a33cc3a583f5061a24a2022c0df04421c8c38e8ce90296161c787853919e61d2c6bf83951efa1c8407880370b0e1c7466e80a119d2052c261800311c2399404b88ff1b12105400b802311d900de1ed80df044233cc3a580368077008401d80131162004c03f87690e9a1c744d288c88077004c4588013004200ec03f80450e9a1c746748e65029623342c6805d011a233c45788fb19ee08c4461867d0681011600982a7116d00ee0108005002622c407a80f1010a004c2c387690ea61d242cd85390e9a1c7466e80a119d2052c18e84d1000600ec2c68d890496105400b84df07421f0429e403b8e3a399446a4023833e0dca010c005011e037c1108cf30e96000c03640098fb61c8c3c680470b3500160098005114e0024458803f101900264538005001200fc4194009914e245400980051005001e3908d7105b2359a002c0070076001408481c900060084041855709a618545a9839d0496357c04a82030046229c004807511b1008e44e807117ae247402288f68043001c01d801310fe017c0098ccb00420acc03888f700460114494407180062502010c02100fd017e6658877113a225426287211ae2359c16c8884807b131449b40078b9e00ec00388a70b0e01c401e88f7009a167426288f0809b0f6c018403d8b0e013402f896105a214fc01e894f05e625d2038c00311c2161c001894100bf26941988f16809b0f6c2c38070800f004c0018007011e22f4010c8b1009a0084463404d8b3a1e343ca87550e3a33746748201009900ee01d805f114e161c00189290132251c022890280bb134400980830816155c02e88af1222052c02080931b49017e009803b00fe0014047820100be023446782f3116222dc04888c0811b23142c3853f067e22e201dc8a709a200ec38e874d00060f6c1f980878742251a036c87d0ed2221a01dc587063a00ea028c3ad035207ea003c5870b0a21d2002c095114e0014003808d11fd001e00188e0800b229c0028023000e011602883db0b0e0a9c184806d0e9624441078cf30fae05540a680a319ce088436c851901d209b470a400780a2001c01180451226027467987d719ce1b6428c88fb12550146101809100790116168803d07b60c744ae83ad0742095a01ec097007a1d2a011c3db0b0e080c1e186c90b361e2c3c6871d041a083c19b82dc800f05641898910800b229c00180451292072400180050a8614ec01180ab0b0e1674494831d000e02bc1b481ed1261001e26183db0b0e04240e48935000e020c38d82ae808b229c0018943093a04240028543008a0a9c184874b0bc224442658cf3029e055c3b98ce70442014407386e0808b001429d8543093a161c08481c900461674040800799e600f400340238b0e1e2c3c6808719e61c746738023044100160228004804f0e5c013400f8612003c252828c813b1d2c3b4400799ce088402884cb0ee21c243898006812b004c468408f802621da045c08306f90216009807f800622ea039c3a10475016e1d086c8807717fc66e40318f2a1d54045401b875a3db41f4838f002d004e00d8013130616540d38dc703a2023c01d8031098e0b3448a88f68063332c34b8790802700c4009807f011e01cc00d81710ab2016c04d88ec80e7000c017828911be16143c8869d00e62372018c07f011e004c00d81710ab2016c10b83d5000600c404a84c7062e02144a740958006006c01881710ab2016c122809b0b0a254a018c289048a16144a04013811e01fc00d8031042e0ed40b88f090006156402d881b002602542b6881f04520c8c1cb87ce80273c240b886150ab2016c10b83b9076a143c04e82271b76366c187837b0cda004a04ec21707720f541da8225013a0c147038806813b021441040958ab205c42c78db30a0a1a345d0408f803604b403fc90300762454453405581362082026c3dd009a313c1f9403b806220ca01ac12b02ca07e2018c01b0ab2012c01a88e9006200d402a801b0ab2012c01d807f0cee253a03fc075121d00ee00d85590076012e36f804a80ab006c2ac815d00aa012c448405582ba1b7c446403580aa00d4047807f072e0254484408f8036057443e40358062015403f808f0b0e08041cb809501222f444d08087014224842ce80f7006a0d7a047c01b02ba229a03fc02f0cf201fa02acecd0fc21d5404b836b0062006c01d802e80970eb4025403b87da108c2e080f700aa00d42b68563034606742ac831d02660dd400681288063000c00d803b0061017e2ac808303ad011618483c28077163467f8f21024e06942b780ef05d20dcc15e80171a6a01f40224031823a006c2ac8031005e00ec268808f00be22b44af890904020242047cf1d1e3e0efc0f4405f8136256201dc559125200c621185c1006215b40d1819d022d006e4c0803b00be006c047809d1306017c78f8f1d076a2a1c2b284330d2e1b643ef87e10e92) (ReplayFast.packedGroup 6 0x84431401187ce019c050801115ca0394393873b062219cc7d0811f076209c416f4011905a2cb4008882109ca206a048c929106602446568c19130214ec2a282b500e102464948833012226040408ae519e61e2c4138868812324a400f89831eea008460c853b12f5023e1eb8102811b0384071804f0f1a161410183d71ade08ec08681110f721ed4370875f05260ffc11c86f1066e1b9a043c277100500ee29d803a80ff01fc41c40859a760012041c8271301009e0138804810333b4002402980521264040401f803e005400240819cc2152c20581ef070609cc69b407f8fea00fc41d407d912202a44a94071800a21a2037c0591022010403d80d680db18542668059081615540f7848700c203346b982bf1e0d019e2c78f6a80bb131c4a7404d86363462025c5ad099a156c1de4049867225da012c151004900f600d803d0087010c4a340478c360ed429280c7024500f600d803d0f3a234201ec03d001e006c2a084d1008b003c30d83d50a4a052c06383a30476160c289806f026a04644c0403d803623944534031863a03dc1cf402b874a003a012c15910c9006e003886880230f5c34080790e96006a007c27d000f0014003807f000a001c14a8319002200ac041803100960014003802b010600940078319010e011a015c007004a01f40028319001e161c390859d01be1e3438e8cdd014204e400785870b3a1e3438e8cdd01421c8406f80050056003c0028295063202b41da80488057198420440078022009400280070056130c01e808301920c7c31a8615033604dc3378067198a143c02e83a4807b0094008800700da0012015c00f0b0e00142ce878b0f1a1e54679871d0eaa339c6748d7f0312052c1ca802b00d9001e002800709860c7c047803d0106156c049403d80fa001e00783db0b0e001c494402b81062c92008c005010a004413a83a4802301140428025011a130c0028319011e0044041802b00621854040819a802301c404680050632156400783db007a0bcc1d083f300221d2a022c0850a1e001402e83a5008a0094048855901060134261808f01271854090409180fa0132042c025011a130c04280050b1a032431a83a51aae15d4388403d807a24fa047c00f07b6161c1ca8f7906022f42046c559001e161c2ce878b0f1a1e54679871d0eaa339c674810f1afd0216002831f004a003c042808d010618540cd804709fe0e545e5408d8d16251a042c04d001e01f4041808480fb0cc44bb404d801e161c2ce878b0f1a1e54679871d0eaa339c6748d7f0312052c1ca80d90d16021a012c005063e0092022c31f00090096022802480970f8c5068d9c808b001409f88d0804b00940028335008a2342012c005074a009402580830c2a066c130877c809723440078005008a012c03e804d000a011400785870b3a166c29c808d021605e478f408d811a25a404d894a811b1af4262897480970014022800f009602340078587000a16742cd84c30a7204ec09e80ef0142030457e8f8517a102363c687950e3a1d54732809712b9012e0028045001e161c2ac804b098601342ce404b827604f407780f301822bf4119402591a2003c1d6858700963c840d285390b361e3438e8ce9029607d403e8025045d022e19b82d2810b0e84023402b87d20a5418c8083004600ac09b82f904a63be2015c0f501e2020c2ab8d35004600ac2088f250a1212440d68f2b0d5e0baa024c5870c95003e002800f018a0c7c4c3813d0266037c26189c70b02012439088d0810334940ec40698752046a00dc3d7061a0fc2007c005063e003c00d80830062022c2ad84d30c2a066c09e80670192030405b8ef9020e06740fb8165083629a42d685af1b4d006e0078005003622744418895061a1314200401b8c6a258c03484070192134473c8d57037e05dc2ac8f9a801f001418f813f001e020c04584d30c2a066c06f80f1027a030443b8ed30efa1a5c00d8d24801f001403f8081113a332c1eb8331001d0206002807f113a221c002807f052a0c7c1f183af047e1a2c0dd889b112222ac1cd83fa80ff18d44b180690192102203bc615086101d6184828c80e309d4120406d89a20dfa034c3a50721018e150800480870724021405f866a034202ec3350165015e0e48056808f0f6c4234045827e00ba01dc3df0b060564061859a806318541ce400f80621672002c903000a087c4198005000602544a3858507b20c4c11883a11ae2003c7d084c301be0cc4041813b063a24a2002c00512ed009e013881a805b0b3c4b940178c32190424a87ba800b240c01d8983002e025439e874b19e6088407180e119ce1f5c18a83d9000a000c01681711cc22bbc4a382f30cfa1b6436d89590682179c10881950d360a4411a402d8076260c04a8017000a000c2a9873d0e9633cc11080e301c2037c67381890ea61d243eb83d90ce60c544a382bb130224a436c824507a639ac34b84c312d63c441a9801b005a256201dc095002e1cf43a587530e9200ec67987d7000a011c2cf84c900c625aa01dc0170e7a1d4c3a48037859e2602013c0271041005e00b8832805b0844148815a802f001430d83b907aa14940b08f5b018e249c2c88013012a00dc034801701be00ac110872119e6130c3a583f5060a00b409e80771de6041a01bc61b077214940b08f5b018e134401b80df0442))) (q (q (ReplayFast.packedGroup 5 0x23430c856080470014007831b003e0a541f48f430f16008c014402786360a541f4824f009a0954044877b058d004e00d87ef001e00141318805003e2cb40078205000a004c40d89951041004e007800504c6007c1eb83350026009c011c00507ce019c05d855902e2163c007829507d2008c17a80510636368a009c01f05820f5c009883480430c6c0f9401f800a001c15a400f801e24a2009c53b00e5003e00f81090026003c0178021069a00ac2a082b50d6a1d3438e818480570a942cd40218042007c009800f005e015c35a87530e92009603680928043004c17d8013001e00bc15d834d0b35007e009800f005e007c35a874d0e3a0f34453401f8026015c0e4800f003e0084419401f8026015c0e4800f005e007c01e84d10c3614944fd83b5069a209c012854712fe259c134803300ed00960078013008a00ba00fc34d104e20ba009c013001e00bc00f802b106e0c442c3806b014e0f0c7c7891110be210429c84c90296009431a804110b100ae0848005056a003c017808f0ea61d24027874b0fae1b643a6871d062200ac4bb88a70b0e0f0c7c7825d0a22130c05086f3092618d46ab402b821200dc15a401f802621a4007802f005a001c00282b51e6218d400f87fb00561af402a882907d606f200fc01f056900b60038f310ff200ac024859c805708041eb878b0f1a1e5438e87551d920fd404583f2803f1fec01d88348027004c04088688027004c084800f005e007c01c885f0b0a014a00fc109003e260c007802f010a00a43ca8755011d00a6027802c8027003c014801b056a004a014c03d1065004e00987ee8043072c268804680230f3438e874d0d69003e46889290022003c0e6801a801f229c1018011000e017c00780c70052134401e801b1306251c26d802107ae1ad41d185d30e961a5451b8f7912b21f5c0c4818d031618fc31e80e705b61b643a18697064a00ac481823500ea18844e28b0d135214dc27d8d410712149a014c011000e017c00d898105760a7c4a34021818e133c014401191a224a4419801115ca1c8c38e8021056a0612010c011004220cc5728cf30f1601bc2da807e80df004445340219252025c00282b500220244572802119e61e2c2fa8005013218d42ac806f12d5026601f88a0812f24a40088f31000a0ad43fd83db0d0201e43a583ee802300444944095898e09e2008c09100220ad44c18005003e20cc5728cf30f1601b44348093877625aa008c0910022000c4198ae50e4a33cc38b878b0bea024c03680950a820644133893c812b2b94679878b0bea1d2c002883d06163792049c021000a015c4314011812233b402b80110fde) (ReplayFast.packedGroup 4 0x9e2004c017003e14fc29c8009004a001400a8001001e2254013c40b0636016430a84cd00f633f466284868013005c013801f000214e400788a10ff6013c3c5878d0fae01e438e8ecd10f201f41d68008804f005c012c005002a00041474023800220da00bc05b002700044534009834a05d401a40018002010c00086b50ea61d2402b8009004a00040078057002600c4419401391a20024007800100ae0f5c1d18f7901be0fcc3a587d70d2a06242e9879d130628dc36c863b0d2e01b42a684ef1a8234544ac400980020e8c1eb83f30ea61d24041400190d2004c0048081001e0014131801f1f06000413b800d8f221a744614001801a003c0028263052a0f9c45e82050001003600f800f000a098c7c1809b001a025445f400d801e0a541f38109040a0fa418d80871ace18ec02680271da2094c12a800d050a04042d3400182de0ea4621800104250026040801f002600242c28b2d12a6008c00940098406007c0078005052a0f9c1688b2d00121de418d80230056359c3c887210b3a00a431d85e70d32037c070878b05fe33cc03c83bf19ce146c2b08619002e19043da893302de0ebc561875f06c609441fe80fc8057008c00f8b2d00b900a600f8b2d0406018c00782d11ace1e44390859d0bce1a643c58cf300f2254c67381970a36)) (q (ReplayFast.packedGroup 3 0x8fc0074011800a002c00f80070006003c5968011007e2082008c31b00420f440344009800221e40028003001e0c6c005801f00022cb40048635079e01a44484009800a002c00f8b2d0006003c18d8007000200640108890800b251c00980050022006a002c017000a00240098023056a004403840238a72003c28785410a7e21b442e840b00b21854266848700c201c418d8cc515bd0026002800900ae218c03587f48013015c0114005802e00240128833000a005400f853f0a76001429c800f013600fc014802712d500a6002831b12de25746008615099a0fa41d681a519fa012c4ec8a08804b00242c388330092) (ReplayFast.packedGroup 2 0x1e0004002800300160f8c14a80070012081c1f68a7f141a0c6c1048a091a320bfc03280f91996004c00680a119ba012478b400d852a0f8c137801d0589002600280030016003c0038015003e00242c3831b0022005c40288c3001a1a7426484c70f86231c4658539004e300200bc0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26067 : (runProg 6 (evenMask 217) (s26067,get4 s26067 0) p26067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have u32 := (R (R (R (R (R Z5730 u39 39) u62 62) u96 96) u103 103) u126 126)
  have u48 := (R (R (R (R (R Z5830 u39 39) u62 62) u103 103) u112 112) u126 126)
  have u63 := (R (R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126) u127 127)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4772,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1733 u33 33),(R (R Z7070 u16 16) u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2616 113)⟩,⟨⟨Z182,Z5105,Z182,Z182⟩,⟨(R u20 Z1005 20),Z6272,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1862,(R (R Z7453 u16 16) u80 80),Z1862,Z1862⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R Z349 u103 103),(R (R Z5482 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1199,Z6458,Z1199,Z1199⟩,Z2182,Z3372⟩,⟨⟨Z506,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z506,Z506⟩,⟨Z1396,Z6640,Z1396,Z1396⟩,Z2329,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4847 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z6146,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7193 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2734⟩,⟨⟨Z247,(R (R Z5163 u62 62) u126 126),Z247,Z247⟩,⟨Z1095,(R (R Z6310 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1936,(R (R Z7481 u16 16) u80 80),Z1936,Z1936⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z378 u16 16),Z5553,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z6498,Z1254,Z1254⟩,Z2219,Z3460⟩,⟨⟨Z542,Z5982,Z542,Z542⟩,⟨(R u32 (R u20 Z1424 20) 32),Z6741,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,(R u49 Z2490 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4958 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z6192,Z929,Z929⟩,⟨Z1823,(R (R Z7400 u16 16) u80 80),Z1823,Z1823⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z285,(R (R Z5250 u39 39) u103 103),Z285,Z285⟩,⟨Z1139,Z6354,Z1139,Z1139⟩,⟨Z1976,Z7537,Z1976,Z1976⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5623 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z6540,Z1329,Z1329⟩,(R u48 Z2249 48),Z3575⟩,⟨⟨Z561,Z6020,Z561,Z561⟩,⟨(R u93 Z1490 93),Z6793,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2527 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5022,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u81 81),(R (R Z6236 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,(R (R Z7424 u16 16) u80 80),Z1845,Z1845⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z302,(R (R Z5435 u39 39) u103 103),Z302,Z302⟩,⟨Z1175,Z6416,Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z7821,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3319⟩,⟨⟨Z486,(R (R Z5753 u39 39) u103 103),Z486,Z486⟩,⟨Z1355,Z6580,Z1355,Z1355⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3641⟩,⟨⟨(R Z590 u16 16),Z6064,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1508 29),Z6856,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2577 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4800,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z663 93) 109),Z6122,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1737 u33 33),(R (R Z7076 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R Z190 u84 84),Z5120,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1009 20),Z6284,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1866,(R (R Z7457 u16 16) u80 80),Z1866,Z1866⟩,(R u124 Z2976 124)⟩,⟨⟨Z353,(R (R Z5497 u62 62) u126 126),Z353,Z353⟩,⟨(R u32 Z1203 32),Z6466,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2186,Z3382⟩,⟨⟨Z512,Z5956,Z512,Z512⟩,⟨Z1407,Z6656,Z1407,Z1407⟩,(R u45 Z2336 45),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4866 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z6156,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1799,(R (R Z7293 u16 16) u80 80),Z1799,Z1799⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z262,Z5172,Z262,Z262⟩,⟨Z1111,(R (R Z6320 u16 16) u80 80),Z1111,Z1111⟩,⟨Z1951,Z7490,Z1951,Z1951⟩,(R u124 Z3035 124)⟩,⟨⟨Z386,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z386,Z386⟩,⟨(R u93 Z1281 93),Z6506,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2233,Z3465⟩,⟨⟨Z546,Z5990,Z546,Z546⟩,⟨Z1442,(R (R Z6780 u16 16) u80 80),Z1442,Z1442⟩,(R u49 Z2499 49),Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4972,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6200,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1827,(R (R Z7404 u16 16) u80 80),Z1827,Z1827⟩,(R u120 Z2867 120)⟩,⟨⟨Z289,(R (R Z5277 u39 39) u103 103),Z289,Z289⟩,⟨Z1144,Z6374,Z1144,Z1144⟩,⟨(R u48 Z2048 48),Z7571,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u124 Z3094 124)⟩,⟨⟨Z455,(R (R Z5636 u62 62) u126 126),Z455,Z455⟩,⟨Z1342,Z6548,Z1342,Z1342⟩,(R Z2266 u60 60),Z3613⟩,⟨⟨Z565,Z6032,Z565,Z565⟩,⟨(R u93 Z1494 93),Z6800,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2532 49),Z3852⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z993 20),Z6246,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1849,(R (R Z7428 u16 16) u80 80),Z1849,Z1849⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z317,(R (R Z5446 u39 39) u103 103),Z317,Z317⟩,⟨Z1181,Z6426,Z1181,Z1181⟩,Z2150,Z3324⟩,⟨⟨Z492,(R (R Z5762 u39 39) u103 103),Z492,Z492⟩,⟨Z1359,Z6592,Z1359,Z1359⟩,(R u109 Z2316 109),Z3647⟩,⟨⟨Z599,Z6076,Z599,Z599⟩,⟨(R u93 Z1590 93),Z6887,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2587 49),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,Z6130,Z714,Z714⟩,⟨Z1753,Z7086,Z1753,Z1753⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨Z194,(R (R Z5136 u62 62) u126 126),Z194,Z194⟩,⟨(R u29 Z1051 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1870,(R (R Z7462 u16 16) u80 80),Z1870,Z1870⟩,(R u124 Z2988 124)⟩,⟨⟨Z359,(R (R Z5524 u39 39) u103 103),Z359,Z359⟩,⟨(R u32 Z1209 32),Z6476,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2192,Z3417⟩,⟨⟨Z519,Z5964,Z519,Z519⟩,⟨Z1411,Z6666,Z1411,Z1411⟩,(R u109 Z2364 109),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4877 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z894 20),Z6170,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7301 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u120 Z2772 120)⟩,⟨⟨Z269,(R (R Z5214 u39 39) u103 103),Z269,Z269⟩,⟨Z1122,(R (R Z6328 u16 16) u80 80),Z1122,Z1122⟩,⟨Z1963,Z7505,Z1963,Z1963⟩,(R u124 Z3081 124)⟩,⟨⟨Z398,(R (R Z5590 u39 39) u103 103),Z398,Z398⟩,⟨(R u93 Z1293 93),Z6516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2238,Z3506⟩,⟨⟨Z551,Z6000,Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2508 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4992,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z962 u17 17),Z6210,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1831,(R (R Z7408 u16 16) u80 80),Z1831,Z1831⟩,(R u120 Z2872 120)⟩,⟨⟨Z293,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z293,Z293⟩,⟨Z1148,Z6394,Z1148,Z1148⟩,⟨(R u120 Z2072 120),Z7636,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3098 124)⟩,⟨⟨Z471,Z5673,Z471,Z471⟩,⟨Z1347,Z6560,Z1347,Z1347⟩,(R u124 Z2276 124),Z3617⟩,⟨⟨Z573,Z6046,Z573,Z573⟩,⟨(R u93 Z1498 93),Z6812,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2552 113),Z3866⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5058,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z997 20),Z6254,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,(R (R Z7435 u16 16) u80 80),Z1854,Z1854⟩,Z2893⟩,⟨⟨Z329,(R (R Z5465 u39 39) u103 103),Z329,Z329⟩,⟨Z1190,Z6436,Z1190,Z1190⟩,Z2157,Z3330⟩,⟨⟨Z498,(R (R Z5777 u62 62) u126 126),Z498,Z498⟩,⟨Z1370,Z6604,Z1370,Z1370⟩,(R u109 Z2320 109),Z3689⟩,⟨⟨Z606,Z6084,Z606,Z606⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u113 Z2602 113),Z4744⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4830 u39 39) u103 103),Z35,Z35⟩,⟨(R Z721 u80 80),Z6138,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1762 u97 97),Z7145,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z227 65),Z5151,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z7474 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z3011 63)⟩,⟨⟨Z366,Z5542,Z366,Z366⟩,⟨Z1230,Z6486,Z1230,Z1230⟩,Z2199,Z3437⟩,⟨⟨Z531,(R (R Z5972 u16 16) u80 80),Z531,Z531⟩,⟨(R u20 Z1415 20),Z6692,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4919 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z903,Z6182,Z903,Z903⟩,⟨Z1819,Z7318,Z1819,Z1819⟩,(R Z2785 u126 126)⟩,⟨⟨Z277,(R (R Z5233 u62 62) u126 126),Z277,Z277⟩,⟨Z1133,(R (R Z6336 u16 16) u80 80),Z1133,Z1133⟩,⟨Z1972,Z7524,Z1972,Z1972⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z403 u80 80),Z5610,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1322,Z6528,Z1322,Z1322⟩,Z2242,Z3536⟩,⟨⟨Z557,Z6008,Z557,Z557⟩,⟨(R u93 Z1486 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2523 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5013 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z6222,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1835,(R (R Z7414 u16 16) u80 80),Z1835,Z1835⟩,(R u120 Z2876 120)⟩,⟨⟨Z297,(R (R Z5423 u39 39) u103 103),Z297,Z297⟩,⟨Z1158,Z6408,Z1158,Z1158⟩,⟨(R Z2107 u33 33),Z7712,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z478,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z478,Z478⟩,⟨Z1351,Z6572,Z1351,Z1351⟩,(R u124 Z2284 124),Z3633⟩,⟨⟨Z580,Z6056,Z580,Z580⟩,⟨(R u32 (R u29 Z1502 29) 32),Z6832,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,(R u113 Z2557 113),Z3881⟩⟩,⟨⟨⟨Z174,(R (R Z5071 u62 62) u126 126),Z174,Z174⟩,⟨(R u20 Z1001 20),Z6264,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1858,(R (R Z7444 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2933 113)⟩,⟨⟨Z340,Z5474,Z340,Z340⟩,⟨Z1195,Z6450,Z1195,Z1195⟩,Z2176,Z3351⟩,⟨⟨Z502,Z5796,Z502,Z502⟩,⟨Z1388,Z6620,Z1388,Z1388⟩,(R u109 Z2324 109),Z3708⟩,⟨⟨(R Z614 u80 80),Z6096,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1712,Z6975,Z1712,Z1712⟩,(R u113 Z2612 113),(R (R Z4760 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4776 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z6114,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1734 u33 33),(R (R Z7073 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2617 113)⟩,⟨⟨Z185,(R (R Z5107 u39 39) u103 103),Z185,Z185⟩,⟨(R u20 Z1006 20),Z6278,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1863,(R (R Z7454 u16 16) u80 80),Z1863,Z1863⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1200,Z6460,Z1200,Z1200⟩,Z2183,Z3373⟩,⟨⟨Z507,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z507,Z507⟩,⟨Z1400,Z6642,Z1400,Z1400⟩,(R u48 (R u45 Z2330 45) 48),Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4860 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z6148,Z767,Z767⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7196 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z255,(R (R Z5165 u39 39) u103 103),Z255,Z255⟩,⟨Z1098,(R (R Z6312 u16 16) u80 80),Z1098,Z1098⟩,⟨Z1937,(R (R Z7484 u16 16) u80 80),Z1937,Z1937⟩,(R u124 Z3029 124)⟩,⟨⟨Z380,(R (R Z5557 u62 62) u126 126),Z380,Z380⟩,⟨(R u29 Z1255 29),Z6500,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2222,Z3462⟩,⟨⟨Z543,Z5984,Z543,Z543⟩,⟨(R u32 Z1425 32),(R (R Z6749 u16 16) u80 80),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u49 Z2491 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4964 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z6194,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1824,(R (R Z7401 u16 16) u80 80),Z1824,Z1824⟩,(R u120 Z2817 120)⟩,⟨⟨Z286,(R (R Z5256 u62 62) u126 126),Z286,Z286⟩,⟨Z1140,Z6358,Z1140,Z1140⟩,⟨Z2030,Z7546,Z2030,Z2030⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z5625 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z6542,Z1335,Z1335⟩,(R u48 Z2253 48),Z3589⟩,⟨⟨Z562,Z6022,Z562,Z562⟩,⟨(R u93 Z1491 93),Z6794,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2528 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5027 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),Z6238,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1846,(R (R Z7425 u16 16) u80 80),Z1846,Z1846⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z305,Z5436,Z305,Z305⟩,⟨Z1177,Z6420,Z1177,Z1177⟩,(R u109 Z2122 109),Z3320⟩,⟨⟨Z488,Z5754,Z488,Z488⟩,⟨Z1356,Z6584,Z1356,Z1356⟩,(R u109 Z2313 109),Z3642⟩,⟨⟨(R Z591 u16 16),Z6068,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1531 93),Z6863,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2578 49),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4804,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z6124,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1749,(R (R Z7080 u16 16) u80 80),Z1749,Z1749⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨(R Z191 u84 84),(R (R Z5125 u62 62) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1010 20),Z6286,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1867,(R (R Z7458 u16 16) u80 80),Z1867,Z1867⟩,Z2982⟩,⟨⟨Z354,Z5511,Z354,Z354⟩,⟨Z1204,Z6468,Z1204,Z1204⟩,Z2187,Z3385⟩,⟨⟨Z513,Z5958,Z513,Z513⟩,⟨Z1408,Z6658,Z1408,Z1408⟩,(R u45 Z2338 45),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4868 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z6158,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1800,(R (R Z7296 u16 16) u80 80),Z1800,Z1800⟩,(R u120 Z2763 120)⟩,⟨⟨Z264,(R (R Z5176 u62 62) u126 126),Z264,Z264⟩,⟨Z1114,(R (R Z6322 u16 16) u80 80),Z1114,Z1114⟩,⟨Z1956,Z7494,Z1956,Z1956⟩,(R Z3051 u127 127)⟩,⟨⟨Z391,Z5566,Z391,Z391⟩,⟨(R u93 Z1286 93),Z6508,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2235,Z3467⟩,⟨⟨Z547,Z5992,Z547,Z547⟩,⟨(R u124 Z1443 124),(R (R Z6781 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4977 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),Z6202,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,(R (R Z7405 u16 16) u80 80),Z1828,Z1828⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z290,(R (R Z5283 u62 62) u126 126),Z290,Z290⟩,⟨Z1145,Z6378,Z1145,Z1145⟩,⟨(R (R Z2053 u39 39) u56 56),Z7572,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z459,(R (R Z5664 u39 39) u103 103),Z459,Z459⟩,⟨Z1343,Z6552,Z1343,Z1343⟩,Z2270,Z3614⟩,⟨⟨Z567,Z6034,Z567,Z567⟩,⟨(R u93 Z1495 93),Z6806,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2549 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z994 20),Z6248,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1850,(R (R Z7431 u16 16) u80 80),Z1850,Z1850⟩,(R u120 Z2885 120)⟩,⟨⟨(R Z322 u39 39),Z5447,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1184,Z6428,Z1184,Z1184⟩,Z2151,Z3325⟩,⟨⟨Z495,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z495,Z495⟩,⟨Z1360,Z6594,Z1360,Z1360⟩,(R u109 Z2317 109),Z3649⟩,⟨⟨Z600,Z6078,Z600,Z600⟩,⟨(R u93 Z1591 93),Z6894,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2588 49),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4818 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z6132,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1755,Z7089,Z1755,Z1755⟩,(R u120 Z2666 120)⟩,⟨⟨(R u1 Z195 1),Z5148,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u17 17),(R (R Z6296 u16 16) u80 80),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1871,(R (R Z7466 u16 16) u80 80),Z1871,Z1871⟩,Z2992⟩,⟨⟨Z360,Z5525,Z360,Z360⟩,⟨(R u32 (R u20 Z1212 20) 32),Z6478,(R u32 (R u20 Z1212 20) 32),(R u32 (R u20 Z1212 20) 32)⟩,Z2193,Z3422⟩,⟨⟨Z522,Z5966,Z522,Z522⟩,⟨Z1412,Z6668,Z1412,Z1412⟩,(R (R Z2381 u112 112) u126 126),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z898 20),Z6172,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1815 u97 97),(R (R Z7305 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u120 Z2773 120)⟩,⟨⟨Z270,Z5215,Z270,Z270⟩,⟨Z1127,(R (R Z6330 u16 16) u80 80),Z1127,Z1127⟩,⟨Z1966,Z7506,Z1966,Z1966⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R Z400 u80 80),(R (R Z5596 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1299 93),Z6518,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2239,Z3512⟩,⟨⟨Z554,Z6002,Z554,Z554⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R Z6785 u16 16) u80 80),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R u113 Z2511 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4995,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z6212,Z979,Z979⟩,⟨Z1832,(R (R Z7409 u16 16) u80 80),Z1832,Z1832⟩,(R u120 Z2873 120)⟩,⟨⟨Z294,Z5292,Z294,Z294⟩,⟨Z1152,Z6402,Z1152,Z1152⟩,⟨(R u120 Z2075 120),Z7637,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 Z3102 124)⟩,⟨⟨Z472,(R (R Z5678 u62 62) u126 126),Z472,Z472⟩,⟨Z1348,Z6562,Z1348,Z1348⟩,(R u124 Z2278 124),Z3618⟩,⟨⟨Z574,Z6050,Z574,Z574⟩,⟨(R u93 Z1499 93),Z6818,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2554 113),Z3868⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5060,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z998 20),Z6256,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1855,(R (R Z7437 u16 16) u80 80),Z1855,Z1855⟩,(R u49 Z2895 49)⟩,⟨⟨Z331,Z5467,Z331,Z331⟩,⟨Z1191,Z6440,Z1191,Z1191⟩,Z2162,Z3332⟩,⟨⟨Z499,(R (R Z5789 u39 39) u103 103),Z499,Z499⟩,⟨Z1376,Z6606,Z1376,Z1376⟩,(R u109 Z2321 109),Z3690⟩,⟨⟨Z611,Z6090,Z611,Z611⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,(R u113 Z2603 113),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4836 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,Z6140,Z722,Z722⟩,⟨(R Z1763 u97 97),(R (R Z7188 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5155 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7475 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u63 Z3012 63)⟩,⟨⟨Z369,(R (R Z5543 u39 39) u103 103),Z369,Z369⟩,⟨(R u120 Z1231 120),Z6488,(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2205,Z3451⟩,⟨⟨Z536,Z5974,Z536,Z536⟩,⟨(R u32 (R u20 Z1418 20) 32),(R (R Z6716 u16 16) u80 80),(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4935 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z908 u17 17),Z6184,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1820,Z7377,Z1820,Z1820⟩,Z2787⟩,⟨⟨Z281,(R (R Z5239 u39 39) u103 103),Z281,Z281⟩,⟨Z1134,(R (R Z6342 u16 16) u80 80),Z1134,Z1134⟩,⟨Z1973,Z7525,Z1973,Z1973⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z404 u80 80),Z5611,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1323,Z6534,Z1323,Z1323⟩,(R u48 Z2243 48),Z3540⟩,⟨⟨Z558,Z6012,Z558,Z558⟩,⟨(R u93 Z1487 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2524 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5014,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z6224,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1836,(R (R Z7415 u16 16) u80 80),Z1836,Z1836⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z298,(R (R Z5429 u62 62) u126 126),Z298,Z298⟩,⟨Z1164,Z6410,Z1164,Z1164⟩,⟨(R u109 Z2110 109),Z7734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z479,Z5687,Z479,Z479⟩,⟨Z1352,Z6574,Z1352,Z1352⟩,(R u124 Z2288 124),Z3635⟩,⟨⟨Z581,Z6058,Z581,Z581⟩,⟨(R u32 (R u29 Z1503 29) 32),Z6833,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R u113 Z2558 113),Z3882⟩⟩,⟨⟨⟨Z176,Z5093,Z176,Z176⟩,⟨(R u20 Z1002 20),Z6266,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1859,(R (R Z7447 u16 16) u80 80),Z1859,Z1859⟩,Z2942⟩,⟨⟨Z343,Z5475,Z343,Z343⟩,⟨Z1196,Z6452,Z1196,Z1196⟩,Z2177,Z3352⟩,⟨⟨Z503,(R (R Z5800 u62 62) u126 126),Z503,Z503⟩,⟨Z1391,Z6630,Z1391,Z1391⟩,(R u109 Z2325 109),Z3722⟩,⟨⟨Z615,Z6102,Z615,Z615⟩,⟨Z1723,Z7039,Z1723,Z1723⟩,(R u113 Z2613 113),(R (R Z4766 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4782 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z6118,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1735 u33 33),(R (R Z7074 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2628⟩,⟨⟨(R Z188 u84 84),(R (R Z5113 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1007 20),Z6280,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1864,(R (R Z7455 u16 16) u80 80),Z1864,Z1864⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z351 u103 103),Z5488,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1201,Z6462,Z1201,Z1201⟩,Z2184,Z3375⟩,⟨⟨Z509,(R (R Z5841 u62 62) u126 126),Z509,Z509⟩,⟨Z1403,Z6644,Z1403,Z1403⟩,(R u48 (R u45 Z2331 45) 48),Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z6152,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1789 u33 33),(R (R Z7199 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2757 u56 56)⟩,⟨⟨Z256,(R (R Z5166 u39 39) u103 103),Z256,Z256⟩,⟨Z1107,(R (R Z6314 u16 16) u80 80),Z1107,Z1107⟩,⟨Z1940,(R (R Z7486 u16 16) u80 80),Z1940,Z1940⟩,(R u124 Z3033 124)⟩,⟨⟨Z382,(R (R Z5559 u39 39) u103 103),Z382,Z382⟩,⟨(R u29 Z1261 29),Z6502,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2223,Z3463⟩,⟨⟨Z544,Z5986,Z544,Z544⟩,⟨(R u20 Z1427 20),Z6772,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u49 Z2495 49),Z3795⟩⟩,⟨⟨⟨Z87,Z4969,Z87,Z87⟩,⟨(R (R Z931 u81 81) u84 84),Z6196,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1825,(R (R Z7402 u16 16) u80 80),Z1825,Z1825⟩,(R u120 Z2820 120)⟩,⟨⟨Z287,(R (R Z5269 u39 39) u103 103),Z287,Z287⟩,⟨Z1142,Z6362,Z1142,Z1142⟩,⟨(R u48 Z2041 48),Z7550,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5626 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z6544,Z1336,Z1336⟩,(R u48 Z2255 48),Z3591⟩,⟨⟨Z563,Z6024,Z563,Z563⟩,⟨(R u93 Z1492 93),Z6795,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2530 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5029 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z991 20),Z6242,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1847,(R (R Z7426 u16 16) u80 80),Z1847,Z1847⟩,(R u120 Z2882 120)⟩,⟨⟨Z308,(R (R Z5441 u62 62) u126 126),Z308,Z308⟩,⟨Z1179,Z6422,Z1179,Z1179⟩,(R u109 Z2128 109),Z3321⟩,⟨⟨Z489,(R (R Z5759 u62 62) u126 126),Z489,Z489⟩,⟨Z1357,Z6586,Z1357,Z1357⟩,(R u109 Z2314 109),Z3644⟩,⟨⟨Z593,Z6070,Z593,Z593⟩,⟨(R u93 Z1532 93),Z6867,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2579 49),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4805 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z6126,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1750,Z7084,Z1750,Z1750⟩,(R u120 Z2660 120)⟩,⟨⟨(R Z192 u84 84),(R (R Z5130 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1011 20),Z6288,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1868,(R (R Z7459 u16 16) u80 80),Z1868,Z1868⟩,(R u124 Z2986 124)⟩,⟨⟨Z356,(R (R Z5519 u62 62) u126 126),Z356,Z356⟩,⟨(R u32 (R u20 Z1206 20) 32),Z6470,(R u32 (R u20 Z1206 20) 32),(R u32 (R u20 Z1206 20) 32)⟩,Z2188,Z3395⟩,⟨⟨Z517,Z5960,Z517,Z517⟩,⟨Z1409,Z6660,Z1409,Z1409⟩,(R u109 Z2360 109),Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4874 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,Z6162,Z776,Z776⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7298 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u120 Z2764 120)⟩,⟨⟨Z265,(R (R Z5181 u62 62) u126 126),Z265,Z265⟩,⟨Z1116,(R (R Z6324 u16 16) u80 80),Z1116,Z1116⟩,⟨Z1957,Z7495,Z1957,Z1957⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z392,(R (R Z5570 u62 62) u126 126),Z392,Z392⟩,⟨(R u93 Z1287 93),Z6510,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2236,Z3495⟩,⟨⟨Z548,Z5996,Z548,Z548⟩,⟨(R u124 Z1449 124),(R (R Z6782 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2506 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4983 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z6206,Z936,Z936⟩,⟨Z1829,(R (R Z7406 u16 16) u80 80),Z1829,Z1829⟩,(R u120 Z2870 120)⟩,⟨⟨Z291,(R (R Z5285 u39 39) u103 103),Z291,Z291⟩,⟨Z1146,Z6382,Z1146,Z1146⟩,⟨(R u120 Z2068 120),Z7582,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z465,(R (R Z5670 u62 62) u126 126),Z465,Z465⟩,⟨Z1344,Z6556,Z1344,Z1344⟩,(R u124 Z2271 124),Z3615⟩,⟨⟨Z568,Z6036,Z568,Z568⟩,⟨(R u93 Z1496 93),Z6807,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2550 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5040 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z995 20),Z6250,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1851,(R (R Z7432 u16 16) u80 80),Z1851,Z1851⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R Z323 u39 39),(R (R Z5452 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1186,Z6432,Z1186,Z1186⟩,Z2152,Z3326⟩,⟨⟨Z496,Z5768,Z496,Z496⟩,⟨Z1364,Z6596,Z1364,Z1364⟩,(R u109 Z2318 109),Z3651⟩,⟨⟨Z601,Z6080,Z601,Z601⟩,⟨(R u93 Z1593 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2589 49),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4824 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z6134,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,Z7092,Z1756,Z1756⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨(R u1 Z207 1),(R (R Z5149 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z7468 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z363,Z5526,Z363,Z363⟩,⟨(R u32 Z1215 32),Z6480,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2197,Z3427⟩,⟨⟨Z524,Z5968,Z524,Z524⟩,⟨Z1413,Z6676,Z1413,Z1413⟩,(R u109 Z2421 109),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4887 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z900,(R (R Z6174 u16 16) u80 80),Z900,Z900⟩,⟨(R (R Z1817 u97 97) u103 103),Z7311,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u120 Z2776 120)⟩,⟨⟨Z275,(R (R Z5220 u62 62) u126 126),Z275,Z275⟩,⟨Z1128,(R (R Z6332 u16 16) u80 80),Z1128,Z1128⟩,⟨Z1969,Z7516,Z1969,Z1969⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R Z401 u80 80),Z5608,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1307,Z6520,Z1307,Z1307⟩,Z2240,Z3519⟩,⟨⟨Z555,Z6004,Z555,Z555⟩,⟨(R u93 Z1484 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5000 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z6216,Z980,Z980⟩,⟨Z1833,(R (R Z7411 u16 16) u80 80),Z1833,Z1833⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z295,(R (R Z5296 u62 62) u126 126),Z295,Z295⟩,⟨Z1154,Z6404,Z1154,Z1154⟩,⟨(R (R Z2078 u103 103) u112 112),Z7660,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z476,(R (R Z5680 u39 39) u103 103),Z476,Z476⟩,⟨Z1349,Z6564,Z1349,Z1349⟩,(R u124 Z2282 124),Z3619⟩,⟨⟨Z575,Z6052,Z575,Z575⟩,⟨Z1500,Z6822,Z1500,Z1500⟩,(R u113 Z2555 113),Z3875⟩⟩,⟨⟨⟨Z163,Z5064,Z163,Z163⟩,⟨(R u20 Z999 20),Z6258,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1856,(R (R Z7438 u16 16) u80 80),Z1856,Z1856⟩,(R u49 Z2908 49)⟩,⟨⟨Z332,(R (R Z5471 u62 62) u126 126),Z332,Z332⟩,⟨Z1192,Z6442,Z1192,Z1192⟩,Z2170,Z3337⟩,⟨⟨Z500,(R (R Z5790 u39 39) u103 103),Z500,Z500⟩,⟨Z1380,Z6608,Z1380,Z1380⟩,(R u109 Z2322 109),Z3691⟩,⟨⟨(R Z612 u80 80),Z6092,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,(R u113 Z2604 113),(R (R Z4749 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z6142,Z724,Z724⟩,⟨Z1765,(R (R Z7190 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5157 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R (R Z7476 u16 16) u80 80),Z1924,Z1924⟩,(R u63 Z3018 63)⟩,⟨⟨Z372,(R (R Z5551 u39 39) u103 103),Z372,Z372⟩,⟨(R u120 Z1237 120),Z6494,(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2209,Z3452⟩,⟨⟨Z539,Z5978,Z539,Z539⟩,⟨(R u32 Z1419 32),Z6724,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z6186,Z926,Z926⟩,⟨Z1821,(R (R Z7398 u16 16) u80 80),Z1821,Z1821⟩,(R u63 Z2802 63)⟩,⟨⟨Z282,(R (R Z5245 u62 62) u126 126),Z282,Z282⟩,⟨Z1137,(R (R Z6344 u16 16) u80 80),Z1137,Z1137⟩,⟨Z1974,Z7532,Z1974,Z1974⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z405 u80 80),(R (R Z5615 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,Z6536,Z1327,Z1327⟩,Z2246,Z3559⟩,⟨⟨Z559,Z6016,Z559,Z559⟩,⟨(R u93 Z1488 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2525 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5019 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z6226,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1837,(R (R Z7417 u16 16) u80 80),Z1837,Z1837⟩,(R u120 Z2878 120)⟩,⟨⟨Z299,Z5431,Z299,Z299⟩,⟨Z1167,Z6412,Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z7748,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3317⟩,⟨⟨Z481,(R (R Z5691 u62 62) u126 126),Z481,Z481⟩,⟨Z1353,Z6576,Z1353,Z1353⟩,(R Z2290 u112 112),Z3637⟩,⟨⟨Z585,Z6060,Z585,Z585⟩,⟨(R u29 Z1505 29),Z6841,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2575,Z3883⟩⟩,⟨⟨⟨Z178,(R (R Z5094 u39 39) u103 103),Z178,Z178⟩,⟨(R u20 Z1003 20),Z6268,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1860,(R (R Z7450 u16 16) u80 80),Z1860,Z1860⟩,Z2946⟩,⟨⟨Z347,(R (R Z5479 u62 62) u126 126),Z347,Z347⟩,⟨Z1197,Z6454,Z1197,Z1197⟩,Z2179,Z3355⟩,⟨⟨Z504,(R (R Z5805 u62 62) u126 126),Z504,Z504⟩,⟨Z1394,Z6632,Z1394,Z1394⟩,(R u109 Z2326 109),Z3725⟩,⟨⟨(R Z616 u80 80),Z6106,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1729,Z7054,Z1729,Z1729⟩,(R u113 Z2614 113),Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z6120,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1736 u33 33),(R (R Z7075 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u20 Z2644 20)⟩,⟨⟨Z189,(R (R Z5119 u39 39) u103 103),Z189,Z189⟩,⟨(R u20 Z1008 20),Z6282,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1865,(R (R Z7456 u16 16) u80 80),Z1865,Z1865⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z5492 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1202 20),Z6464,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2185,Z3378⟩,⟨⟨Z510,Z5954,Z510,Z510⟩,⟨Z1406,Z6648,Z1406,Z1406⟩,(R u48 (R u45 Z2333 45) 48),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z6154,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7200 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z261,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z261,Z261⟩,⟨Z1108,(R (R Z6316 u16 16) u80 80),Z1108,Z1108⟩,⟨Z1943,Z7489,Z1943,Z1943⟩,(R u124 Z3034 124)⟩,⟨⟨Z385,(R (R Z5560 u39 39) u103 103),Z385,Z385⟩,⟨(R Z1278 u17 17),Z6504,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2224,Z3464⟩,⟨⟨Z545,Z5988,Z545,Z545⟩,⟨(R u32 (R u20 Z1430 20) 32),(R (R Z6779 u16 16) u80 80),(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,(R u49 Z2496 49),Z3799⟩⟩,⟨⟨⟨Z88,Z4970,Z88,Z88⟩,⟨(R (R Z932 u81 81) u84 84),Z6198,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1826,(R (R Z7403 u16 16) u80 80),Z1826,Z1826⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z288,(R (R Z5275 u62 62) u126 126),Z288,Z288⟩,⟨Z1143,Z6366,Z1143,Z1143⟩,⟨(R u48 Z2045 48),Z7567,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z6546,Z1341,Z1341⟩,(R u48 Z2260 48),Z3595⟩,⟨⟨Z564,Z6030,Z564,Z564⟩,⟨(R u93 Z1493 93),Z6799,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z3850⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5030 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z992 20),Z6244,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1848,(R (R Z7427 u16 16) u80 80),Z1848,Z1848⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z314,Z5445,Z314,Z314⟩,⟨Z1180,Z6424,Z1180,Z1180⟩,Z2136,Z3323⟩,⟨⟨Z491,(R (R Z5761 u39 39) u103 103),Z491,Z491⟩,⟨Z1358,Z6588,Z1358,Z1358⟩,(R u109 Z2315 109),Z3645⟩,⟨⟨Z595,Z6074,Z595,Z595⟩,⟨(R u93 Z1534 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2586 49),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4811 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),Z6128,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1751,Z7085,Z1751,Z1751⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z193 u84 84),Z5131,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z6293 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1869,(R (R Z7461 u16 16) u80 80),Z1869,Z1869⟩,(R u124 Z2987 124)⟩,⟨⟨Z357,Z5523,Z357,Z357⟩,⟨(R u20 Z1207 20),Z6472,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2189,Z3413⟩,⟨⟨Z518,Z5962,Z518,Z518⟩,⟨Z1410,Z6664,Z1410,Z1410⟩,(R u109 Z2362 109),Z3760⟩⟩,⟨⟨⟨Z61,(R (R Z4876 u39 39) u103 103),Z61,Z61⟩,⟨Z883,Z6164,Z883,Z883⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7300 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2770⟩,⟨⟨Z267,Z5208,Z267,Z267⟩,⟨Z1117,(R (R Z6326 u16 16) u80 80),Z1117,Z1117⟩,⟨Z1962,Z7501,Z1962,Z1962⟩,(R u124 Z3080 124)⟩,⟨⟨Z395,Z5589,Z395,Z395⟩,⟨(R u93 Z1292 93),Z6512,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2237,Z3501⟩,⟨⟨Z550,Z5998,Z550,Z550⟩,⟨(R u124 Z1455 124),(R (R Z6783 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2507 113),Z3814⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4989 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z941 20),Z6208,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1830,(R (R Z7407 u16 16) u80 80),Z1830,Z1830⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z292,(R (R Z5286 u39 39) u103 103),Z292,Z292⟩,⟨Z1147,Z6386,Z1147,Z1147⟩,⟨Z2069,Z7612,Z2069,Z2069⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z466,(R (R Z5672 u39 39) u103 103),Z466,Z466⟩,⟨Z1345,Z6558,Z1345,Z1345⟩,Z2272,Z3616⟩,⟨⟨Z569,(R (R Z6042 u16 16) u80 80),Z569,Z569⟩,⟨(R u93 Z1497 93),Z6811,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2551 113),Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z5045 u62 62) u126 126),Z141,Z141⟩,⟨(R u20 Z996 20),Z6252,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1853,(R (R Z7434 u16 16) u80 80),Z1853,Z1853⟩,(R u120 Z2889 120)⟩,⟨⟨Z328,Z5464,Z328,Z328⟩,⟨Z1187,Z6434,Z1187,Z1187⟩,Z2156,Z3327⟩,⟨⟨Z497,(R (R Z5772 u62 62) u126 126),Z497,Z497⟩,⟨Z1368,Z6602,Z1368,Z1368⟩,(R u109 Z2319 109),Z3668⟩,⟨⟨Z605,Z6082,Z605,Z605⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z6934 u16 16) u80 80),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,(R u49 Z2591 49),(R (R Z4743 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4826,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),Z6136,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1761 u97 97),Z7111,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z221 65),Z5150,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z7472 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2999⟩,⟨⟨Z365,(R (R Z5530 u62 62) u126 126),Z365,Z365⟩,⟨(R u32 (R u20 Z1218 20) 32),Z6484,(R u32 (R u20 Z1218 20) 32),(R u32 (R u20 Z1218 20) 32)⟩,Z2198,Z3434⟩,⟨⟨Z525,(R (R Z5970 u16 16) u80 80),Z525,Z525⟩,⟨(R u32 Z1414 32),Z6680,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4913 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z6178,Z901,Z901⟩,⟨Z1818,Z7313,Z1818,Z1818⟩,Z2779⟩,⟨⟨Z276,(R (R Z5227 u39 39) u103 103),Z276,Z276⟩,⟨Z1132,(R (R Z6334 u16 16) u80 80),Z1132,Z1132⟩,⟨Z1971,Z7522,Z1971,Z1971⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z402,(R (R Z5609 u39 39) u103 103),Z402,Z402⟩,⟨Z1310,Z6524,Z1310,Z1310⟩,Z2241,Z3531⟩,⟨⟨Z556,Z6006,Z556,Z556⟩,⟨(R u93 Z1485 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5012,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,Z6220,Z981,Z981⟩,⟨Z1834,(R (R Z7412 u16 16) u80 80),Z1834,Z1834⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z296,(R (R Z5301 u62 62) u126 126),Z296,Z296⟩,⟨Z1155,Z6406,Z1155,Z1155⟩,⟨(R u45 Z2095 45),Z7667,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z477,(R (R Z5681 u39 39) u103 103),Z477,Z477⟩,⟨Z1350,Z6570,Z1350,Z1350⟩,Z2283,Z3632⟩,⟨⟨Z579,Z6054,Z579,Z579⟩,⟨(R u32 (R u29 Z1501 29) 32),Z6823,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R u113 Z2556 113),Z3880⟩⟩,⟨⟨⟨Z172,(R (R Z5065 u39 39) u103 103),Z172,Z172⟩,⟨(R u20 Z1000 20),Z6260,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1857,(R (R Z7442 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2927 113)⟩,⟨⟨Z334,(R (R Z5473 u39 39) u103 103),Z334,Z334⟩,⟨Z1193,Z6444,Z1193,Z1193⟩,Z2171,Z3339⟩,⟨⟨Z501,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z501,Z501⟩,⟨(R Z1383 u31 31),Z6616,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u109 Z2323 109),Z3699⟩,⟨⟨(R Z613 u80 80),Z6094,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,(R u113 Z2605 113),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4841 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z6144,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7192 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2731⟩,⟨⟨Z244,Z5158,Z244,Z244⟩,⟨(R Z1091 u81 81),(R (R Z6308 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1928,(R (R Z7477 u16 16) u80 80),Z1928,Z1928⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z374 u16 16),Z5552,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 Z1243 120),Z6496,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R Z2212 u47 47),Z3456⟩,⟨⟨Z541,Z5980,Z541,Z541⟩,⟨(R u20 Z1421 20),(R (R Z6733 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z6188,Z927,Z927⟩,⟨Z1822,(R (R Z7399 u16 16) u80 80),Z1822,Z1822⟩,(R u63 Z2805 63)⟩,⟨⟨Z284,Z5249,Z284,Z284⟩,⟨Z1138,Z6350,Z1138,Z1138⟩,⟨Z1975,Z7533,Z1975,Z1975⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z406,(R (R Z5617 u39 39) u103 103),Z406,Z406⟩,⟨Z1328,Z6538,Z1328,Z1328⟩,(R u48 Z2247 48),Z3564⟩,⟨⟨Z560,Z6018,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5021 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z6234 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1838,(R (R Z7421 u16 16) u80 80),Z1838,Z1838⟩,(R u120 Z2879 120)⟩,⟨⟨Z300,Z5434,Z300,Z300⟩,⟨(R Z1169 u31 31),Z6414,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2116 109),Z7776,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3318⟩,⟨⟨Z483,(R (R Z5696 u62 62) u126 126),Z483,Z483⟩,⟨Z1354,Z6578,Z1354,Z1354⟩,(R u45 Z2298 45),Z3639⟩,⟨⟨(R Z588 u16 16),Z6062,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z6849,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2576 49),Z3885⟩⟩,⟨⟨⟨Z180,(R (R Z5100 u62 62) u126 126),Z180,Z180⟩,⟨(R u20 Z1004 20),Z6270,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1861,(R (R Z7451 u16 16) u80 80),Z1861,Z1861⟩,Z2966⟩,⟨⟨(R Z348 u103 103),(R (R Z5481 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1198,Z6456,Z1198,Z1198⟩,Z2180,Z3359⟩,⟨⟨Z505,(R (R Z5817 u39 39) u103 103),Z505,Z505⟩,⟨Z1395,Z6636,Z1395,Z1395⟩,(R u109 Z2328 109),Z3726⟩,⟨⟨(R Z617 u80 80),Z6108,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1731,(R (R Z7068 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2615 113),Z4771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26067 ok26067)
