import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1080956280485314600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575609) (lf 8265006128515753967656) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 1153022668803866632) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355901063) (lf 3178809) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 1008922877850550356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 8855337975369133785142) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478765) (lf 7305649324896429572116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938927759) (lf 3539301) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 98966650126366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 1130504671472320532) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 8560262117887677497380) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 11544059948) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 131954281152576) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 972885277557686299) (lf 1827027) (lf 1827027)) (node (lf 17248887001) (lf 17181884534) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 1135014320024813612) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910847266882) (lf 8264925065921484406828) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3195205) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142112669538808283150) (lf 1080987068958376032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 9298122889031309770816) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484325) (lf 7305649325995941199894) (lf 16980484325) (lf 16980484325))) (node (node (lf 1224988445433233416) (lf 3482023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 116559507521576) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1130538756467507222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 8560118003799113007142) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579343) (lf 13087801408) (lf 14966579343) (lf 14966579343)) (node (lf 2056363) (lf 138552827412566) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 138004682096720) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 9002902928456405270596) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3293463) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 1008913530995081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 118756651761676) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206988890464952330) (lf 3178833) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 3691421747) (lf 116557896908816) (lf 3691421747) (lf 3691421747)) (node (lf 15973728398) (lf 8855446079352376918102) (lf 15973728398) (lf 15973728398)) (node (lf 17114734831) (lf 1044917583902015510) (lf 17114734831) (lf 17114734831))) (node (node (lf 945853788350218387) (lf 3473789) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1130512369261789222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 108864805060676) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 1548461) (lf 9371729702649489375262) (lf 1548461) (lf 1548461)) (node (lf 17248821471) (lf 76974940848136) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544365527102) (lf 1153040265150922822) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 7379562419573154644020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 7969732108252646506510) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371702673355143708688) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 134151425392676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447049751) (lf 878296495001272336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331240) (lf 123157382692916) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 119311441764553) (lf 16846274670) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249001717) (lf 2097232) (lf 17249001717) (lf 17249001717))) (node (node (lf 125905424130181) (lf 963857187447791646) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 9371954882630858309662) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (lf 17249067249)))) (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 100616656707719) (lf 783720897659125804) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559293) (lf 7896107275837910876200) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926016521) (lf 3473723) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 129752305074196) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671480971) (lf 3228009) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 116558836432926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972894631594852500) (lf 1130533258775068692) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12617678988) (lf 11678277678) (lf 12617678988) (lf 12617678988)) (node (lf 1007679) (lf 117661166649416) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 140750642249755) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913527000) (lf 1044936275599687736) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 878307492130979886) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295834821) (lf 9297969755648862617644) (lf 14295834821) (lf 14295834821)) (node (lf 7986798663) (lf 6125057699778824273932) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294115631238) (lf 3342661) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403384971431) (lf 1135039060579942512) (lf 131403384971431) (lf 131403384971431)) (node (lf 1933508) (lf 9298239982621621616704) (lf 1933508) (lf 1933508)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3342709) (lf 9731956877) (lf 9731956877)) (node (lf 93696104703966975552176150) (lf 138549740404776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 16845668388) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 8560262118987189125158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1581215) (lf 13423370312) (lf 1581215) (lf 1581215)) (node (lf 4362575917) (lf 139653010145376) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 17181925456) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050138345532) (lf 1044942872669454404) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 1144013269854871604) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512007) (lf 9371765740242601426990) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 134149814779916) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731940491) (lf 3293521) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 138548129792016) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 9372026976508780085344) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485231) (lf 7231871364596804927524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 3383707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 109962840309806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1130538757541249062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 17181474884) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 7305577260705321746440) (lf 942181) (lf 942181)) (node (lf 141304358953151) (lf 140751984590928) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 1144019866924638272) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 8855337974269622157364) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145129) (lf 91268994875406) (lf 16175145129) (lf 16175145129))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 8264961079325340647440) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 1130504670935449612) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 7305739405685070168100) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 954842291477438480) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384969) (lf 2097275) (lf 14564384969) (lf 14564384969)) (node (lf 17249001705) (lf 135254426697816) (lf 17249001705) (lf 17249001705))) (node (node (lf 6641602578041397330052) (lf 1134993975838007326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 8264916056523206393896) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851)) (lf 141304358904001)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 864785690951942188) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 9371846801737359360040) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 8560181037701221892104) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083120300038) (lf 3375425) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062944631225090188) (lf 1080981569252753494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 9371954895824997842998) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 882786896194338836) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3195245) (lf 11745222791) (lf 11745222791)) (node (lf 65425170178103) (lf 138549069316126) (lf 65425170178103) (lf 65425170178103)) (node (lf 1761367) (lf 1130493676490096662) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 11140726822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1130531063107223622) (lf 6510338135) (lf 6510338135)) (node (lf 1153056760108089528) (lf 1153040264211398712) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 872488965) (lf 3244303) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1135014320159031342) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369674949) (lf 8265006130714777223212) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 7969732107153134878732) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3260743) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 86871082516496) (lf 131403384938639) (lf 131403384938639)) (node (lf 15839297676) (lf 9298239987019668127816) (lf 15839297676) (lf 15839297676)) (node (lf 69826438324271) (lf 129752439291926) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1130534359360454692) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 14228676692) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 7379454321087469649950) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 140751984590875) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8560262135479863541828) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 1008913531129298998) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430036103) (lf 8265105211006091182126) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 6051198666989325418510) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731940485) (lf 3359063) (lf 9731940485) (lf 9731940485)) (node (lf 1482805) (lf 9297870661063897497616) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756624) (lf 138005084799003) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040911023) (lf 101166076067876) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 3506559) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 16845832248) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 135253218738246) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528357404677) (lf 756694358199435294) (lf 55528357404677) (lf 55528357404677)) (node (lf 4228309039) (lf 7896161313535881281566) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 675614716265152520) (lf 1892581) (lf 1892581)) (lf 9445881521099734106302))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 963880284506996808) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 8265105214304626065460) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 118756785979406) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 3473761) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 9298113855443775946768) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1130538755796418572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 7969876235535350530084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118208171532423) (lf 1080971122617221136) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 123157516910646) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 1130522266074546232) (lf 15101272265) (lf 15101272265)) (node (lf 16577798329) (lf 135255500439656) (lf 16577798329) (lf 16577798329))) (node (node (lf 8412526040113556504708) (lf 774711505823563816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 7379508369780556333096) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 9127460872) (lf 7315726437) (lf 7315726437)) (lf 17249050817)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 963864884029186092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 140746615816200) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111943) (lf 3506497) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 8855392024062220468288) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 1098959680724140052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3309935) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 98967321215016) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1130512368188047382) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 130853024677926) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671546511) (lf 12214362166) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 140750776483867) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 8781713129760258621496) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 963869287243235380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 91268860657676) (lf 16577847527) (lf 16577847527))) (node (node (lf 93468018966667) (lf 3195211) (lf 93468018966667) (lf 93468018966667)) (node (lf 1071961176664260750) (lf 98965710602256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845455) (lf 9371954912317672259668) (lf 16040845455) (lf 16040845455)) (node (lf 132507192090799) (lf 882787995705966614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 11140382747) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975162423) (lf 129754720993336) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 123158188507280) (lf 15033172035) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980123837) (lf 9297933719155262193694) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 1130537662727225452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 1044943972181082182) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 954868679756505152) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 82472901722126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988677) (lf 3178841) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412501) (lf 7084306408210998558736) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 1130512367248523272) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 118758262374436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 105565196386356) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549287205854937160) (lf 16846094424) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310323415) (lf 15838576720) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95119098552453) (lf 819744752982736926) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 9298122870339612098590) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (lf 17249067261))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 1144024269602144328) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 17181032462) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 3162467) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 9372080975723843518480) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1130485979774369812) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663525096) (lf 1153029267752779812) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963857191810515078) (lf 10940039198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 109964048269376) (lf 516157) (lf 516157)) (node (lf 761883) (lf 140754334187576) (lf 761883) (lf 761883)) (node (lf 17248985273) (lf 135255768875116) (lf 17248985273) (lf 17248985273))) (node (node (lf 88858040197222780681601030) (lf 954870334661230632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 7379517376979811090472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 130851011411976) (lf 7852630117) (lf 7852630117)) (lf 17248952513))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 1134999476013858856) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744825) (lf 8855301938875533361192) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304034852) (lf 7305793433487435923464) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 1080980469741125716) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135164195684672269221896) (lf 9298059833138968330294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930661) (lf 8560027921910960783380) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671497359) (lf 3424615) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759956) (lf 100066161770526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 1130512368053829652) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 9076770951952484466724) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220749) (lf 11543273516) (lf 1220749) (lf 1220749)) (node (lf 516147) (lf 138551351017536) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130522266879852612) (lf 2056415) (lf 2056415)) (node (lf 17248886969) (lf 7305793459875714990136) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1144008871808360492) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 7379508371979579588652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3227973) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 1144037461594194016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296242312) (lf 8855446067257749012544) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906676909) (lf 8560027923010472411158) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225023080250851340) (lf 3178869) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93694038668630720082395158) (lf 117659019165736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 140747555692566) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 1153022670817132582) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966841503) (lf 13422362659) (lf 14966841503) (lf 14966841503)) (node (lf 1126004373065187498) (lf 139652339056726) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101321375) (lf 138005084799056) (lf 15101321375) (lf 15101321375)) (node (lf 2072701) (lf 9076689904751377694788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 1080962877555081268) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988890464952324) (lf 3211601) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 130856783495310) (lf 9298239994716249522262) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735727) (lf 1107967979624726550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 98967723868206) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 137999850012710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783987) (lf 13153992772) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 7379508364282998194206) (lf 16980091053) (lf 16980091053)) (node (lf 17248821465) (lf 78074452492296) (lf 17248821465) (lf 17248821465)) (node (lf 115457101795695841518534718) (lf 1153049061244076102) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 1080969471201927232) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 7822320306140008218676) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 8560027918612425900046) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204107) (lf 3391835) (lf 17043571204107) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 6715398548333900709904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1130484879725854732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 135250937036836) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256632915856606773254) (lf 783705504496336912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384981) (lf 16846323828) (lf 14564384981) (lf 14564384981)) (node (lf 16577896681) (lf 127557845188696) (lf 16577896681) (lf 16577896681))) (node (node (lf 99517413499013) (lf 963877533244899358) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 9298239963929923944478) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (lf 17249067233)))) (node (node (node (node (lf 155659) (lf 3326211) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 878297596391964716) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559289) (lf 8265042157312772997160) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 3506491) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1144030862041055299) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 17181081620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 1130537656821645332) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 9076870031144286797860) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 11677491246) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 123158724870216) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 140754334285892) (lf 8389402717) (lf 8389402717)) (node (lf 1153056760913526968) (lf 1062950674377605176) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 963865983540813870) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576645) (lf 7896026213243641315372) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631236) (lf 3162439) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 131403384971407) (lf 1144046255204073539) (lf 131403384971407) (lf 131403384971407)) (node (lf 1605772) (lf 8855392028460266979400) (lf 1605772) (lf 1605772)) (node (lf 69826572574827) (lf 10066984982) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731956873) (lf 3252619) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 139649252048936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 1130504672546062372) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 1153040263003439142) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 14227767331) (lf 1843359) (lf 1843359)) (node (lf 8389140541) (lf 138554572243056) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 1130531064315183192) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 1098986069003206724) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 900819991971561526) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 8265006131814288850990) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 135249326424076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11610988683) (lf 3391829) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 139647641436176) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 9372081019704308629600) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 7969741127546529169444) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 3408255) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 13288210502) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9371765731446508404766) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 666607517010395144) (lf 843843) (lf 843843)) (node (lf 141304358887647) (lf 140753058463824) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1144021520621748288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 9298059832039456702516) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789159081) (lf 101164599672846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603750411) (lf 3375457) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025331) (lf 7822284257551779889168) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 137998105182220) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 8560118002699601379364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 963849490866397200) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 2097403) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249001689) (lf 17181638744) (lf 17249001689) (lf 17249001689))) (node (node (lf 8412526040113757855906) (lf 1135014319085289502) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 8264925063722461151272) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819)) (lf 141304358772929)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 878307491996762156) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 8265096200508301541416) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300036) (lf 3408193) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062952877763674252) (lf 1080981565829988419) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502109321) (lf 9371846814931498893376) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 8560172037099036901396) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 139648580960286) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 1130494776001740822) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724904574675183108148) (lf 118758396592166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 1130533262130511942) (lf 8523620447) (lf 8523620447)) (node (lf 1153055660596461752) (lf 8707908139066776682552) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1144021519413788718) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295801989) (lf 8265096202707324796972) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 92368640737296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040845511) (lf 9372081006510169096264) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 134150485868566) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1130537657895387172) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 12348686392) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1581201) (lf 14362632278) (lf 1581201) (lf 1581201)) (node (lf 12953559221) (lf 8264898036627138740254) (lf 12953559221) (lf 12953559221)) (node (lf 53332555800657) (lf 140754334449752) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975676) (lf 1153040265016705092) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 1080963977066709046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503777927) (lf 9298122879135705120814) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960348811304) (lf 81373390077966) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11611021453) (lf 3408215) (lf 11611021453) (lf 11611021453)) (node (lf 31339638579237) (lf 9371657637358869921808) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078722576) (lf 738665113934135304) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 107763145932836) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408773) (lf 3539327) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 16845930564) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 17181491270) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274378863047984037892) (lf 878296495940796446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 8265096195010743402526) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 8559964864919107715080) (lf 1925349) (lf 1925349)) (lf 9445881521099733975230))) (node (node (node (lf 10134560903) (lf 3506479) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 1080973869248479299) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 8855446060660679245876) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 127552879132686) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 9371900831738748370960) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 1130493675953225742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124990184) (lf 8560172045895129923620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782210711) (lf 1135014318145765392) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 131953610063926) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905638600) (lf 1130533261190987832) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577667257) (lf 17181769832) (lf 16577667257) (lf 16577667257))) (node (node (lf 1368103) (lf 810740302842593320) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8264952085320225423400) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 118756383326216) (lf 7852597349) (lf 7852597349)) (lf 141304224686305)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1008900885470511148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 9298167911833444024360) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3522881) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 972888033719779464) (lf 9298113881832055013440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980517101) (lf 6125057705276382412822) (lf 16980517101) (lf 16980517101))) (node (node (lf 44531361898509) (lf 3375473) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 100066832859176) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 137998776270870) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 134151559610406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095703) (lf 12885426211) (lf 12819095703) (lf 12819095703)) (node (lf 2056383) (lf 139652204838996) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 140754334302278) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 891820483728162884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 1008905279020367907) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504451858498) (lf 9298167914032467279916) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 101164465455116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 100065222246416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15973728454) (lf 9298239993616737894484) (lf 15973728454) (lf 15973728454)) (node (lf 140203907735783) (lf 8560172038198548529174) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 16845684774) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 134152767569976) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130537662861443182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 1107994367903793222) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 3020251147) (lf 963875879145463872) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453701) (lf 7379517383576880857140) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 6125057700878335901710) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 31339638464533) (lf 7379454313390888255504) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 137997836746760) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 127554355527716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238650327059) (lf 711647910458277904) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 109963242962996) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346977352) (lf 16846225512) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310323383) (lf 15972810832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692598437) (lf 864777994370547742) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 9371909846634584522782) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 7969732104954111623176) (lf 1925351) (lf 1925351)) (lf 141304359002353))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 963886874261880899) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 8265006136212335362102) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764565946538) (lf 1153022669206519822) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 9731956875) (lf 3195235) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 92369580261406) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130493676355878932) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 7969885242734605287460) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 10603749406) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 116561118134336) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 891820483057057819) (lf 1007711) (lf 1007711)) (node (lf 16443580633) (lf 17181802604) (lf 16443580633) (lf 16443580633))) (node (node (lf 88859811120685952419553314) (lf 963862690173468712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 7896026211044618059816) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 134149546344456) (lf 7315693605) (lf 7315693605)) (lf 17248821441))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 1144006675268616232) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559295) (lf 9298023796645367906344) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 882780299124572168) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 1080980471888609364) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 9371846809433940754486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 9076536755975767752724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 3178857) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 105563719991326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 137998642053140) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1153040262869221412) (lf 16577880243) (lf 16577880243))) (node (node (lf 1548437) (lf 13087637548) (lf 1548437) (lf 1548437)) (node (lf 516139) (lf 139650862661696) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130531062973005892) (lf 2056403) (lf 2056403)) (node (lf 17248755897) (lf 882806687403638840) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 1144021519279570988) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 7822230229749414133804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986864231) (lf 6051207673089068548108) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454313395251101828) (lf 3260741) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567594852366) (lf 1144037459110920259) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1486246156182241290) (lf 9298167925027583557696) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16980484269) (lf 91269531746326) (lf 16980484269) (lf 16980484269))) (node (node (lf 1225023080250851336) (lf 3195253) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855654) (lf 123156577386536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 11006148635) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 7305793449980110340134) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 13423108168) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 138005219033168) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347516) (lf 1153030369411907652) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 78582687194285503361908741) (lf 3359007) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128105521160357) (lf 1080971125033140276) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430052551) (lf 7896026214343152943150) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 129751768203276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940491) (lf 3244369) (lf 9731940491) (lf 9731940491)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9372081014206750490710) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 91270471270436) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1130522264866586662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 118760409858116) (lf 16577880279) (lf 16577880279))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 8264952079822667284510) (lf 2072765) (lf 2072765)) (node (lf 140752589668568) (lf 81372987424776) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358953199) (lf 1044953867785797712) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 1135012667535679552) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7896107282434980642868) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 8781388847497343172622) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204103) (lf 3490139) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337380) (lf 7822203192758487072784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921232) (lf 17181212708) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256777044238822162438) (lf 864770297789153296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 138550545711156) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509769) (lf 16846340214) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896665) (lf 129756868477016) (lf 16577896665) (lf 16577896665))) (node (node (lf 125906229502117) (lf 1008895937332641822) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9372080983420424912926) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 7969741112153366380552) (lf 1925315) (lf 1925315)) (lf 17249067201)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 127004935774343) (lf 810742501865848876) (lf 127004935774343) (lf 127004935774343)) (node (lf 1153027620231151800) (lf 8855337967672552390696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 891787498379329544) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 1008923975214694486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 8855446061760190873654) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177963) (lf 828743700665794580) (lf 16175177963) (lf 16175177963))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 123155906297886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1130538756333289492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415221) (lf 101166210285606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 34636696838159) (lf 13087653934) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558540946620442) (lf 131954818023496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 138001997496390) (lf 8389369941) (lf 8389369941)) (node (lf 1153056760913395896) (lf 1071957873766563896) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1008913530592428078) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495621) (lf 8264961094718503436332) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 7231862344203410636812) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1144052854756982908) (lf 105015105872015) (lf 105015105872015)) (node (lf 15839297676) (lf 8265105225299742343240) (lf 15839297676) (lf 15839297676)) (node (lf 69826572574823) (lf 118757322850326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 3277175) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 95669054717996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 1130512369127571492) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664330421) (lf 1153049059096592422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12953313425) (lf 14228414548) (lf 12953313425) (lf 12953313425)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 1130537661385048152) (lf 1826975) (lf 1826975)) (node (lf 141304224719085) (lf 1107993268392165444) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468516) (lf 900827140072210486) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118210990497927) (lf 8265096203806836424750) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040680) (lf 17181016076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155211) (lf 3424597) (lf 1155211) (lf 1155211)) (node (lf 16308920467) (lf 6641539514444890226704) (lf 16308920467) (lf 16308920467)) (node (lf 1513271053890756680) (lf 2056219) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718439) (lf 8560036937906308562980) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 3441023) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 12348489755) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 118760544075846) (lf 17114783927) (lf 17114783927))) (node (node (lf 29140078370853) (lf 17046683715) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 8559955857719852957704) (lf 942147) (lf 942147)) (node (lf 141304358887615) (lf 1153056759033544792) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 954873077803057219) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 108861181181966) (lf 15638012073) (lf 15638012073))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 9298023783451228373008) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 1130531059214909452) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 1153022670682914852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782145171) (lf 963877532305375248) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 116560447045686) (lf 12416639145) (lf 12416639145)) (node (lf 15101272277) (lf 1130512370469748792) (lf 15101272277) (lf 15101272277)) (node (lf 17249001657) (lf 129757942218856) (lf 17249001657) (lf 17249001657))) (node (node (lf 8412490009117514285188) (lf 1144001175226966046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 6715425583125804515368) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 107761266884616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050865)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 954857684640227372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 9298113868637915480104) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 972852292208951304) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454791) (lf 3440961) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709974640019669132) (lf 1080981571400237142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 7896161332227578953792) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 891794095449096212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6420178585566483398790) (lf 3244399) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 94569274638376) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775720983) (lf 16845553686) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549875) (lf 127554489745446) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 12214255651) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130537660177088582) (lf 6510338079) (lf 6510338079)) (node (lf 2056315) (lf 8781695115361749106744) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 819754099167117364) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15369543813) (lf 8265105209906579554348) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 8781388846397831544844) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 94567664025616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966907023) (lf 9298122900026426048596) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 135249997512726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260727) (lf 118759604551736) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1843345) (lf 14362001475) (lf 1843345) (lf 1843345)) (node (lf 12953559213) (lf 7379472335485979164702) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1130533264412213352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609606910140) (lf 1153049061109858372) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962452104) (lf 1080971125167358006) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127008023044231) (lf 8855446057362144362542) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960214593576) (lf 1153002877996924942) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187981) (lf 3424599) (lf 1187981) (lf 1187981)) (node (lf 64325255864371) (lf 6420223621556246741008) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 16845438984) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 108862657576996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295670933) (lf 10939924496) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 16845946950) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 14496235600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414891845003001860) (lf 783713201077731358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 9298113863140357341214) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (lf 9445881521099197104318))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1080973874818842696) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 9298167918430513791028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196810) (lf 3514795) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101716973625493) (lf 9371954874934276915216) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 16845488142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 9002893903664964468772) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782145159) (lf 1143993478645571600) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526441) (lf 138550679928886) (lf 12953526441) (lf 12953526441)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 130857722298476) (lf 17248985321) (lf 17248985321))) (node (node (lf 30239724216359) (lf 819747502097350696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 9297969753449839362088) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181)) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008913530458210348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1153040260990173192) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 8265105220901695832128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091565) (lf 90170020102166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898505) (lf 3408241) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 105564391079976) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1130533258909286422) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 135251071254566) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966579351) (lf 12886237248) (lf 14966579351) (lf 14966579351)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 138003205521488) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 7969885260326791331908) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 1008905283517022260) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027664485213765386246) (lf 9371954890327439704108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3293515) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 105562780467216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14899789966) (lf 9372026969911710318676) (lf 14899789966) (lf 14899789966)) (node (lf 16175194343) (lf 891795194960723990) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 1130504672680280102) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390102) (lf 135252279214136) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (node (lf 1548469) (lf 7895990176750040891422) (lf 1548469) (lf 1548469)) (node (lf 1585320401323098192) (lf 1130538762775740532) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902529086) (lf 140750776565830) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 1006706695) (lf 1006706695)) (node (lf 7181033515) (lf 1008911880586788928) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 7896026217641687826484) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257833) (lf 90169483231246) (lf 15638257833) (lf 15638257833))) (node (node (lf 11610988677) (lf 3277145) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864357) (lf 7895963147455695224848) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130522262853320712) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 129753378816036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371475) (lf 756694357259911184) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511056563710617616424) (lf 116560312827956) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1549291054346960968) (lf 15838576667) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310192311) (lf 16375513168) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517145063557) (lf 900827138461597726) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 8855446048566051340318) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (lf 141304359002337))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 1008922875703066708) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 9298023804341949300790) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 3228003) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1130494775867523092) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 8560181053094384680996) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 11275624488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 117660629778496) (lf 499755) (lf 499755)) (node (lf 778267) (lf 1130512371275055172) (lf 778267) (lf 778267)) (node (lf 16443580601) (lf 17181818990) (lf 16443580601) (lf 16443580601))) (node (node (lf 88859811084653856798556166) (lf 1008898686447255592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 8264961092519480180776) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 17180983304) (lf 7852564549) (lf 7852564549)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 783720904101576748) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559225) (lf 7822320299542938452008) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 7969876220142187741192) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1135023662652096579) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 8265096208204882935862) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429613) (lf 9932767252) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911371) (lf 3211625) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109380) (lf 1130522263658627092) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16309182643) (lf 9003056033251550101540) (lf 16309182643) (lf 16309182643))) (node (node (lf 1548429) (lf 11677319203) (lf 1548429) (lf 1548429)) (node (lf 516123) (lf 116561655005256) (lf 516123) (lf 516123)) (node (lf 16779034834) (lf 1130538759554515012) (lf 16779034834) (lf 16779034834)) (node (lf 15638143161) (lf 891813886658396216) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 819750800632234030) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 8264952087519248678956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 82472767504396) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 3293509) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 1144037463741677664) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906414733) (lf 9371954901322555981888) (lf 15906414733) (lf 15906414733)) (node (lf 9298240007368016167084) (lf 101165136543766) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 131952670539816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 11006861348) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443416757) (lf 882796791798988838) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302673) (lf 13422362691) (lf 1302673) (lf 1302673)) (node (lf 4362575925) (lf 138553498501216) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 17180524571) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 972885277557784644) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 1135006073083625524) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8264961095818015064110) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 130851279847436) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3260753) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 131951059927056) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 9298240000213807661152) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 6789149506826970382372) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801122309) (lf 3359103) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1130537658029604902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 7231790284410349322248) (lf 843877) (lf 843877)) (node (lf 141304358953183) (lf 1108004263508508752) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 1135014321366990912) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 1153011674090078222) (lf 16175145161) (lf 16175145161))) (node (node (lf 25839664226311) (lf 3539291) (lf 25839664226311) (lf 25839664226311)) (node (lf 93091568025198314593337364) (lf 9297942718657935556624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610195) (lf 16845471756) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 7231952429390097743908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546408279781031942) (lf 900827137522073616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 2097179) (lf 15101272279) (lf 15101272279)) (node (lf 16577896633) (lf 134154915053656) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229436549) (lf 1008913529518686238) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 7084324435803647606824) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (lf 141304358904033)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375365) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 819749701120606252) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 9298059825442386935848) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 7969885227341442498568) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 1008923970718318659) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 9298167919530025418806) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 7305793440084505690132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508531) (lf 131951999451166) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098997070629994644) (lf 140754333892628) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727329300533) (lf 108862791794726) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551816850382935736334) (lf 12080021539) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130522267014070342) (lf 1826911) (lf 1826911)) (node (lf 1108019664322756792) (lf 1098979471933440056) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1080959575597277230) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118569510) (lf 7305649320498383061004) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 1144052856904466556) (lf 131404458746023) (lf 131404458746023)) (node (lf 1933452) (lf 9371954905720602493000) (lf 1933452) (lf 1933452)) (node (lf 69826572574767) (lf 127553416003606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 3309943) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1130522264732368932) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 107764488110136) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100797073) (lf 14227767363) (lf 15100797073) (lf 15100797073)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 1130538760896692312) (lf 17114587295) (lf 17114587295)) (node (lf 1153060609606975724) (lf 140750642348100) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1008906383028650038) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503909063) (lf 9298113871936450363438) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 1153040261258608652) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3539285) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 7822131135164449013776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791027728) (lf 138004682096667) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140203773452463) (lf 1153012775078117412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 12349038648) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 127556637229126) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528357437477) (lf 17047249022) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 7231799291609604079624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099734106334))) (node (node (node (lf 4765048839) (lf 3408175) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 954873085252239432) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 8265096207105371308084) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 9530114062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81604190059559036492267526) (lf 3440993) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 7822320286348798918672) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1130537656284774412) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 7305793448880598712356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488007) (lf 1080943082922860560) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703145) (lf 117659958689846) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564368585) (lf 138001057972280) (lf 14564368585) (lf 14564368585)) (node (lf 16577798361) (lf 130857453863016) (lf 16577798361) (lf 16577798361))) (node (node (lf 8412526037914533249156) (lf 1144021518340046878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (lf 17249050849)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 963864889196724268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 8265105207707556298792) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1044909887320621064) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 1135024764781297750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 8265096213702441074752) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177957) (lf 1044916484390387732) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 95668786282536) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1130504671606538262) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 129753513033766) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 131955623329876) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1130538759688732742) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 1153049060304551992) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 954870335466537012) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9371909854331165917228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 9076536751577721241612) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 95667175669776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 8855446078252865290324) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 17181098006) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 127555697705016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843393) (lf 15033720928) (lf 1843393) (lf 1843393)) (node (lf 1581245) (lf 8264916051025648255006) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 140754334580840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703804) (lf 972886377069412422) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 6051207674188580175886) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611021453) (lf 3539287) (lf 11611021453) (lf 11611021453)) (node (lf 64324987412517) (lf 6715371526736136437776) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 11006509092) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 9664225296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438565960) (lf 2056272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805995245751) (lf 15570108496) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413531813) (lf 878297595452440606) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 8855401012569777553438) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163)) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 1135017070347386952) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 9371954894725486215220) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 134149948997646) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196806) (lf 3539297) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025317) (lf 9298239956233342550032) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 137998239399950) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663541480) (lf 9076680879959936892964) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 819742003734659206) (lf 1144021517400522768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864792845495992488) (lf 139650191573046) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007709) (lf 1130538758749208632) (lf 1007709) (lf 1007709)) (node (lf 17248985305) (lf 134156257230956) (lf 17248985305) (lf 17248985305))) (node (node (lf 56628003282983) (lf 864783498371137576) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 9371756729744811786280) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 129751499767816) (lf 7047258149) (lf 7047258149)) (lf 17248952545)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1080958479508570156) (lf 1384489) (lf 1384489)) (node (lf 55531042021381) (lf 9372080988917983051816) (lf 55531042021381) (lf 55531042021381)) (node (lf 7986815079) (lf 1153049057083326472) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261177481) (lf 3178821) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 1080987066810892384) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 8855401031261475225664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177901) (lf 7231862349700968775702) (lf 16175177901) (lf 16175177901))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 65425170161703) (lf 109962437656616) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 1130537656955863062) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 17181229094) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095695) (lf 12885450816) (lf 12819095695) (lf 12819095695)) (node (lf 2056371) (lf 131955757547606) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 138004279394384) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 8560181070686570725444) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 1008905279020490804) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736542807803314182) (lf 7379508373079091216430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 9395896332) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206973497100812292) (lf 3342667) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 109960827043856) (lf 1466419) (lf 1466419)) (node (lf 15973531790) (lf 9372081013107238862932) (lf 15973531790) (lf 15973531790)) (node (lf 132507192058031) (lf 972859988790345750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 3441021) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 138550008840236) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390070) (lf 17181376568) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 140754334679156) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902398014) (lf 8560262136579375169606) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 7231862345302922264590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1417357) (lf 3342681) (lf 1417357) (lf 1417357)) (node (lf 64325255864341) (lf 8855193839290336739344) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 130852890460196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371463) (lf 774698305241579536) (lf 47830836371463) (lf 47830836371463)) (node (lf 1405154423445291048) (lf 117659824472116) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 123709622509781) (lf 16846258284) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 16509747280) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 954849988058832926) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 9298167906335885885470) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (lf 141304359002305))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 1008922871206674499) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 90169885884436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 16845537300) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 9002902910864219226148) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851398) (lf 11274838056) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499739) (lf 123158187999296) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 138001863278660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443449529) (lf 17181868148) (lf 16443449529) (lf 16443449529))) (node (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 7379562412976084877352) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p37948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104431485170881216e18982df10b643ea455c8ab126a206c047513184a22c7a897d01b115944b6474886083a7074c44f512b8bc61b52296c5f10ca114a629685290b0d44a68918650a24f1944892c43f224742a448245fd881e17f42748426a243209444788b5087d42de16f8148887b104421e45498832122c85b45478a8e16042a4511f89ae151237ec6fd0c2617b288ec4eb084d446e30984ff21713f9e20b8fe6a2330c8487d51178a322e2288ac6290a3e1102889c19d1f1544468778063121a023c411c8e91045443e03980a6869f18fc03b8456869b0d341cb834ea13706ec84d50fb837a43ea886c04b221701dc053510982fa05ec00a81030145441e0de8315045207fc862865281df03bc882c85d106324ac41851038bd217742988456a20300540088176a1ff17a42ea90d90e1210dc09e90fd802205e287dc62300d607fa87cc1bd02660c4c0ff816510be20fe48b883e86131d2c3a6817a860b0c241c88304a1ef06043cc859307b61efc7e98192a1eb16942228540a033020c80c50238b561b043e74c2987da408a0bfc3ab074e0ea4614417b82fe00740bd506d8e9a41b2879c1c300a207a2723c3cd0b2a424a1abc35706b62da2721ce431c7e1b7472350f1928221ae490886aa1df188432850ed84b20a92875c61703e143a627d8586843b0f9c1f5821ca1cf105c30b81f10296033401650e5960a2c041aa8b029f1b0f941a34f8b826a05e27c4c5d10ba61b5236ccf891f1a1b647c54fe3854a1e647f150e38c1e402a0e9c935115610fa01dc1bb007609d40e950e1826a055a86fc15506053d6e05981149eb33d647ad86d91ead43760e290db8c820872813c3df204d22361c6889d11190c9e193894d10fb24cc43e50d989b21c22492c8ad126e249286bc1c704c200b2860c0632181435618a81fea1a7007c2f650d18c5a10fe208843ea19f0b0c1d150cd838a18f42f650cb9fca206a864c13d0a52138a863c937103943167f28904919323a446450c3a1522302860c411087e02344558935103542fe23f846519b142f66ba82db1a1542ee278893f119b24cc4664fdd8f2e3f7285cc417092642de0268436a16b17b43cf90b38e06161a858c38d11222524442493b87960fda408c93b102223b42db50af87561e92856c1f51e2910962078424a157104421d50a9926a22aa3d2c7970f49429e03980a2a14b093412a82050145428e5618abb02c22ac2850c797075e1e9284ec79f2139427e20785f508e2109284ec6ff0b0d426e16d85f7007e0752440c5f508ea194242dc35f10b624d4440509984be02dc08a50978e5a1eca84ac5af07de1f52849d0850b6d424621484aaa11f1e742d3875d0fa5423633386f8a1170f8c3ce87430fca1f4a82ec3cb20b942261d5858b0b22421e2dc908587f61fae47988f511311ed63ce83e30b421fac3e9863907721ed433a907aa103168484050838f361c7c3db50818f3a1fac83fc3e30fa914962928813109141f63d085ab0d8e1f541cc867aa0f71e6c3d987b50dfa18342f640ab8386012c30a82f7048607ba054c0ab002202a2401c073015120060078803100141e63ce87430fa6160438450778b721f0483acfd111d541ce1f687d6a0e3071419a823f043541be2fb81d2a0db0fa43e8506b89f2161a834c0b7054e0452833c7410b921942823c0090002411a832c2cb0745418e393878ea0c30b0c1a4505f80ae055a82ec3ab07f5416e3fb90598ff206e282bc6670945415609a817c8faf1e743eb4883922e220a829c41703860164016505189ae161a41cc9371071413e4298906914f23a4453504d833205dc011811490a724dc429504b86aa2c62824c1370745216602a82fd02ad20364068858a08f17d4328900d084d237648b88dca08b161c46ac3950311211646a8844a0870bbc30a87010e5d41060ec802ca05b40b4422503f8d520ae240cc845103240f647585b8a0771e7410e863d0c821f5a81cc641043540de0e2821ca06b11147a65033827605da818c13502ed40be08982b8a05b2524475502b82a6053401650298226409e12f82b8a04b405c2dc50238f3a16ac36987d4a0430714321821ca03f19f413c4829925620a241dc917107540763cd87b4a03724dc45050198c86086a468c8eb12922342434c93d10d1405e7ed88ec91ab252449c48139026235280acb1303522e1242bc8a711d2215a809c3b51ff94046450893711b5403e12f8ff68fa31e743e8500d914224dc483500b8cea1a9a4a3c9470dc521e643c8933127d402612f82b4a00f097c35181db051d13f627e8586928f251c4a4891a923f0f6c5e34815902a247a802cfd11271400e1a89001873a0af27ffc1c703920e8a7fec25f05253fee3cd83c30d4a1eda7f4c3c91fd13fe67f683f69fef075c1dd828c90ef24f443b4ff58836161a7f9c68504f93fc61618fef84be0eec1d14fed9fb6224a7f5c3bb05253fa616083269fcf184c21b485190a23f9649a885a91f3254c44dc3f7102f205c44d47ff8ffe23e42e74fe38f82253c438c92110e121b64a4886c9fc304d40164fdf89ae142a7eec6e30f5224747edc93d12753f660c083cd07f606547ebc8911fab25244224fd392a2213647a884c9fa325244a34fcf877a0c021ffc3fb07fb251c4a4889086f30ffc1bc83fc8b7b06042ca83cd032516ee2de85750b75) (ReplayFast.packedGroup 6 0x3bec1a99109049a3b54837834502f644462d684bca0df41bc5c4510986a601cc4a4824ca103069c7c54efb80e642041208efb06a6457488251078b7e12f2882c93d097e18c4334876f21cd43fe2c084bca1cf12fc25e84af0b5616b433a817b02f21b5416483e50691420676b9081212f119476d508180e60d4c12689491da93bee1a980731dae3bec49e84bf1fe618c420b8609086e12f42c185ad014605ec0bc812d059200a425786750bda1d1c38b90fe9df709344a48efaa0df41bc76c4fe9815e0a7c079910503f93bee7f48efb08ca3c02837c5171dc5413676d82291d8940ee31e82189fe73fcc77d845b1de13fce23784631ddd3a0e2cf84bc90773a0c2328e80801f20ec0074fe988f6118c77e49498c86115a49ec63508ad24de7fa9194926701e4884492d8c46441a495c46d222124860e190e6922f11ac88b490380f24132480c1c5207523fe1d88ff291fb01fc8d948f588d2455237ec4170df923ce037915691d3104488a48e780de45e2472c1bb20dd238e3cd90968f6b1ed4840418f8302063a0cac18103291eae3cb87aa83ab06ec0ea4421881e1082211c40f084522761aa8fe8832f06040cb41938302064a0c8c181032108060de820083f306f40fc4441882211020fec1bd03f907ee0de81fa8f7b1e643de47c38f321f0a3dfc7990f7d1eee3cc87ba8f4f1e5c3d344438822110a3d4c7970f511f063cc87c0808311d4020484f913a213a45dc8f51175223e47a88f29017223c4054833911e20ca415c88f105520964478824910f23a4443480991d22022459c8e911652106474884090cb24844324837924220da317c9330c5d22e649e88b8900f24f440348bd929222f243dc94910f5238648b892c911724ac44548c592562312444c9371111209e49b88268c5f240c31746039202180a2e7c8ff0b9d22fe47e85ce8aff239c2bf48bd91c215fa45dc8e50afd22e6471857e894b22fc252488b91761292444c8b90949221e45e84a4871b222c1c6480f91120e32403c887071901164078044801f201c0074805900a003a404c809001d202e405800ea38f178c35351038102440a8a4c07322bd44d60379134869f10641a750eb88d6452210ec1c5043943660e190ea8bf71e7c86c403b8bf600ea864c41b2191408e3ce9022a1a301bc868509b845e426a83fc79d20fd41a603d90688e131e7c384426b838e09aa3e7c79d0f9d1f4e3ce87d28fab1e743ea4219838a086210bc1c5042d07c60e181f083df070c0f741eb838607aa0f6c1c303d908560e282148cf71e8433d47b38f361eca3d8c79b0f611ebe3cd87ae88af106422b42cf83920b3a271c41b09c507a60e181e88f6f1e6c3db503980fe40e287cc5ab21f114fe31f853ea0e301fc838508f87d2423a84ac79d212940860419020a38b01a40378e5aa2530e741cc83488877188420891290875468626b8540905b20b444f514588ea451214bc23d231507fe31181bd234207fa148c29107260a5a8e1c6c50de54706026848b014d46fe05780f2a23b1b1437b4041808244728dec61f234244628ddc48d083214bc1a751b9831606e27f8c3e51fe146de09584bea36704d48d951b580ea08f489e4863911e218a8adc22922b546ce1a2817ca363035425751af865e0e8a8d6c40b0371210e37d851f0642210a8d5d0c50c9d46a60268493221d469e33a84baa34b169c83951a385be2c628a2c0411102403488e485b8452216a421c1650e82451442151a1a18a194281cc1c5068a40e28cfd1230c9d46762d28544a2d745ac0b2519b838a0cdc3208216a33316b425d513d838a44f28cbc8ed119724f4465511d881e17d488e518d882246328cad09d0b0e04f42714427881e109a8c9c1bd03fd456e0de862322b544863109120a1b701fc0e2834521b5419e310843e921f188c0de81ff10c6223c487893120cd462e0e2918aa32300cc047518f821600b28c6c519088140660e283372031462e19a9018a2ab17cc87751258c42449289ec641227943e636990728a7714ec8aa4913896a161a29fc419010214fc22b48fb8d66173c489893711f541de03590f8926b164c83b4911926e2442416c935105924564958914a313012405351338c1244ca494c8630e26223c4945187833205e28c2c12b0145460e2d58ff4a26714048994885929222141c651818cca17b28bfc59f0b8945f61de83a2a2f7171c21f5179862644d28bbc049014545d60e29018a2e71d048a28862a2e31d4c1a6516f809202828b2c0af22c9236e03788daa2db0ed4146516b9086223c46f51698ea6151a21bc417086d45968b290faa2cf10fc8b2c0f322c720c44575161843e457e023812d01414576023812d014520f649a883ca2b70c4c0ff5141916645043a048dba1f644b4049c1bd0125228645084eb126e236c2ae5159826605928abc4110642445489a912da25a22ca8aac5350b0d454e0cc817aa2a3137c8a7c5a50b0d453649b88a10bf9452e3a185eca293018c87d43438b561f5a19ec33d06860e8a8a3c4890cdd45164478930a28724dc47d85cea28323a4497421b838a086a89fc00502c943560de8061012718ac86a409181220004049513d866e086a899c417226544ee13383a2a18f431c4505139806e17f289bc1bd0c560c840ff513380ae44ca89ac1bd0c5a07fa838c63720e144ce2488436a1f7)) (q (ReplayFast.packedGroup 6 0x22b4413913f017d398e86888ad037a01a42088073229244247318e2b031602bc7c581791cfe04c488a4fe98a5a003c76b8ed5091e01dc245915f22123b4c71580af007a3b6c41c8829914620a405f4f0789d6156277fd0d12186133a77ec3e907453bee46e88b09cbf43ec28b8e5e9df301cc0504ef38be21b7c3254eef87f639861fe87c09cbf22c446e855a914301ac8ad404191420102296c00f0cda3b6c007824d0a5a087c22c8e5f1cb73b1476a88f31cb5397e10f845909163b1476985f5237a396e7718e578eda3b92296c52d001d39467718ee10ec23b92296c24d0132087c22c8e511d3a3b143118ed521a2471485489050ca214b42fa8edd094e3b4a728c099013a087c22c848d09163bbc72b8e5b1cc2397c31185f5228a394409a905506160d940ff815709ca411a777c21f1d8a3b64769862300ce17d48a281ff06163a7482a8e7e914b10fc36e919e90bb0c5c28d8b6e8293010427588a520362374483855d0996194a007ce5d029201d4007824110b93b9e36286f4905b03cc41684229d433a8474f8e2500d202bc74dcefd01e5003e0a48075001e2176053804d008e12aa0e9cedb1da6074c715400f90ba003c0a4807512923b5c74e821f1daa01945c485191d353a8e0a781409d373b6c76c862122ba10fc71588ad2152406c48288391da6446c7708e338be6194241cc03d213d052672e8149001e217471988391d463a6a41cce3310ba003c0a48e9d10722e2428f8e818ee23b8a41cc85d001e052474080a9022e38cc74e812d1cc6434445a8863115e20c44568b89107218b40de8069082214640ae8161040203ac7688e2b1db2200401e90b69c6738cc0a44e81843e09247198e9d1d023a8e5c485191db21e047674e819df63b42719d1111da905260a48e5c9c5f140421b4149801e21740a48e2f1d3a2c7c76a904d1712146428f8ed90ee63b8a717c149001e217474e824d043e3b6c76a8ec521a223cc8548ee3120a1d9c77088f5069f20ec76c4149801e21741a781491d3a2e2458f904d0caa20ee3c28ee48cab3b6428d8ee282933b5c007807722ae115c30d821f0292045c0968fe8829301dc051804722122afa01cc5ad07ce0692007ce5d20de217476b909700ea25240078241014e46243bd802f009a011c32a87810f0e0c147738ef900ca38bc7408eff1dde02bc09982df09de103c88b400fa12e01d44a4906f10ba3b5c7798ea3009a446c03280a3014e08f40968e33015e003c8838572801f45547838ef309ca140441d8305026600e416f81491326003a8bcc38f06a1445e0a4800f931e003a84bd09720de43163c08ee4a16f01947158ed3015e446c304913301e23b8485c8e7f02ba139401c90b6a12f431484b8ed69e0f3c1c2328efe9c6738cc2328e2ea18b3b5c8378077127a455c22b90c50bb617448ae91172172140425787850dee06241e083c50d4d431603b893d049a029c0269116a0df3b5c8628077127a41ba77dc3131df53ba616281409dcf3ba422d8ee6a09b413476846559d42116c74f41d3807a427c31081d28ca719542e38652a25b389428c8e30a247183c2574fe78a0a3f9a888c0771279431676a84631db1400e2d781a49a5b34b42c34ea39d4611947504ec987ca400a404c80910c138a60348e631c5240e431b8219053203dc4178831203622bc21f85c70c52109477b4e2980d238a476480af01e23bf64178831203622bc8bd84249deb1814373866e90bb217477a8073002a05e449e91109df3116c77c4e358ef6143242ece5d10ba02a408b80731dea00540bc818b1c6a3b5c0268047222e00bc25f8efd0c7a086414c8ed500d23b6c07b8621106222bc21f4efd9daa01a47318e291d923b34057909f105a03c2731c0691dfa434271acef5002a01cc8ab90e702f1217672e8e351dae01cc77a804d008e087c00a8179031605f4185885d0136398c8629109823638aa862c21f00e60c2c42e80691db6188421f8efd915e20c40788e65815e38aa731ce2f02362afa71aced700e63bd40268047043e00540bc818b02fa0c2c42e809b005e115c4a491570c3638d47318e651cbe1b7484f900d22f138d6039821f0616217477e811b1c6638a471a8e2d00ce464c36e90c522f13bf6039821f06162afc42ed12d2212046c057885d1de73bcc77e84711ddd217622b89490c36448c033919310ba20c407851099c6611c47164ef580e6029c8848ef504923b42884cef500e6028c053812d221247248e5823d1da1472e10f8ed5238b3b148e28efb1cfe0c2c82a51c5a38a104472e8ec51c5606f48688efb015e00e445a830b101604c40be51c9843e045c22b894922ae186c7f451b39faa064a7f4ce5d1d8a3b7c71580671fd1442676b9109212d444e88984c0a21301cc0538949049a455c8845195919224328bcc5f50c9d455e31d8456a2ab3bac2328ee8a12f425c76a512d9cc611c472f51239d9a11c476451179db611c4769510986da44160bd90e78b5a1302840d0c309a541be76c847b1db53bee868912d22693bce232845b1de53bd603980a706a601cc77d906f0482028c0969105210224f487f8e7f21ce0d4c33287690ec60c1428584371e0a2d6c5c382df09d63bd2873c93d097e18c41a9866921cd41be837821f1df6442476a8edb0c423b9472e877700d23b8421f912322a9445601c8800a0df) (q (ReplayFast.packedGroup 6 0x48b612c8939128221b44358815054609e411286e0a45714fc25f52298c2a18443db522784b209f2912c3c520390b9e38882e6a447081401652218fc21b0c836521f88a612fa90ec7ef0e421eca90dc0fb01711a661078f8c8d1f1a6434785eca4330f3c3df5217875e1c443d3521584be041436983ed0571484e35787c0a423075c125520f85860c0a906cfed0f4d482e3078436a4133fe43d352078e6248160ac834ca40708241a3520187ee47fe7f687a885cf0ebc17387a6a3fb21f442451fb8c7a085a8fccfd10f8147de16484db028147d61118f14a3e70a348f8c61103dd47be33e87a8a3db075c18051eb89ae150a8f4c07b0059479e3578946a3cb1a7c8f1c0d70525251e4a387c0a3c30f6c3df88799fa60652173c87905cd477e1ce828ea3bb135c28351db8e761efa8ecc2c11109475e31b8216a3ab18540f551d380aa07a28e8c1590e620d2a8e7c2030565473630581eaa397182c8a3c04b03d944462479110a22b18248a348578086445442b85fc9fc301e47f051c98c5a07f28e2c137059d46fe06f81f083a701ec0e951bd8c4601842e4919305820f44407c2a510e2203a8cfc5a10fa503de03d80f6a31b188c440517b910a219c13e516780a207b2295c6170a551c0638082ce9c6f185c02c8e36a2cb08647f8821aa2c701fc19a821aa2c3015430a82fd03dd38be2438e2ea2b719e41355155806a023a89fc531090e2522295c059086d149e29585270b0d229630e88a49fcf015c7f34e5184763942896c8c5103d449e17a81eea22b0b7488a51178c02109288ac5ff03a9444e230843ea20f189c018811f21814416161834aa16f190c10c500d884a40343275097824e028a81dc61503dd3c0e021845f03aa413c8774ef785860f941a54ef18096029a750c3bb1ff93a7e03a80a69d37182c0f64e8589ae453a454c0430c023a1416d880d915220340ea4e8589d6109a732c0470145394631b860b1c6f086c10c81ef1fe207b2718c61703dd38b630b81ec9c53012c0f44e258b4a1302457c5a50a8120fe02580a0906301c4051482d824e02822e4c623045607f228ac0610456464224bc69f0de5074e15881678c7a40da07bc2b1207502fe77d90aa801f01b48c6400b8e2a17b2003ce5d017e01d476b80f70482457c88480bf01ee090403a915f0c6e086414c800f092a123c24b845903a601a40038167001638c4057803d1d35002e03a82410c6e086414c915f02ce01a410d830b0a2a44b4712843d115e22c4418883f01e6002c0b2451580d202bc01e80f31d4220c428c88af0879059e03481670a2a458c21e400783a601a405f80f7048201d48af863704360c2c10c8299001e125424b84592072001c7188f03015e18a48b3400780d238b42e48f8b0316001c7148831007a22bc87d8e368b9320b42e48e36905b01a4057803d01e620b441884eb115e43ec7424e2d80d238b48b28ef683a703dc007848f1da9059e77885191d3d03de07b8ed7017e01d4007845902ce124c0e98eda850f0a1c05ac677016920b6057882c91eb0f7420648ad8b6e22e447641d380d23b4c0e991611159059e07b80691dae10e40078459093223d48848edb0c4210fc854890502cd23d676d80f70872003c24c8069017e01d422c8621087e22bc4188ed9212e18f447a809f025a086414c8e6501e523d605f80f700d2003c22c8621087e42a4482804d00ea028410f88f51ca2145c5615097887212fa82dc6dd1dbd3fa616182fe9e17190410c482983060c1207bc00f01ee123476a418d859617ea07bced51db2003c24580f7022e04b476d818d1dad145674f8e2d00ca46fa0c6ced31c5602bc41c803d105103de07b800f0916063210ec2670bd9063605f807522de003c76b915f22123b4c73f84eb21222b020a4c581098103de007809f017e01d424584591db2087c3218ed701ee08740c691091db63b4c0a4852c831b3b5c78586a903e634a474e8ee521462b0c55882030a36195428a818d156e1d3456587bb129e254c43888170546095c1be833d07f6102455e4f0b9db63b7c77286dd20b62b1a10ec21d1dfd03de10f8ed701ee3fa47858eda89fb13f449b4f0b9e163b4c771861f1102241c80d883920df060c7154fe98c8612cc1a290db02fa1b4c09e875f0f3e161a785ced31fd2187c77140f7a2263b6c785910481eb0674260400781ee001c07a4f0b843e0d147698fe90c3a187c7854fe9a28a39fa783c33502f522b631085f5224d1726034862921f6145c45688af1162406c41888e101e61d0400185c908493bfe2d681a49cc719e405ac0b504d5396e806864a817f397405f8ec48a5b060c73f40bf9fd23b5c00784590a5a398c74e80bf092e3b6428c84951da6434445888dd1e0e39fc72d818321a222b480d8e2b007a17f4779c77d1dc1396e74e8ed106262dbc1a688278ed23b9205fc00f08b23fa476b90d12152241445a88630c5a01a42968edb1cc63a748ad8ed1017e44241a78edb0872116476b854d0932059e77984a71db902fe00784591fd23b5c86888b510c63b6c034852d1cc63a748ad8ed1069e003c22c8fe91dae3b6c2968e631d3a146422c90d1116a218c034915b1da222c441f88af106210e472d8eff017e062c07b80f103ea002c0b340bf916a218c8ad8ed11dca102c2d888af106206e40968e2b015e03cc0fa88b1107e) (ReplayFast.packedGroup 6 0x4dfc36093a2a74f0ad49d382b8843b3ffc10e83a2a753014474d539f87964e7a9d3c07b04354e960eb824ea747199c3f086f6a7431f84980539f8792311a9cec2c707454e6e20b841909314e660748194a72f05840c7539580fe24029c9cff521ad4e462508499009a3be29c7c02302f9214642881d4a71b01c4801537fa6fe2dfa9c5c1f51e3d4e0603a8214a6ff4dfc33e83ab06a60de44498fdb0f5216343d2870b27014e0e05b826a85d30ba41d1537f87560d4c9bf837911263f6c9c153898b5e0fbc3eb53878b1a1a143d4538582aa06229c1cba516761a147bd87a90ef216349c0d34d17294dfe1dd80df03120bd4148537d83060c1a9bdc6cf0bd94de612b82a2a6ef42540dc53758eaa17b29b9c7e118514dc6131867aa6df1d3487c536d87923fe29b5c59903294da61e68194a6cf037c25753658782037c14953638d861bc29b0c81707f54d7e1f383a2a6bb10a4254535b82c24d662cc8192a6af0eec0aa935581be06229a6c56f02aa4d329a9c1df04a94d4671681ed0096128a9a7c42b0c314d36214850ea697112425f53498bda4d0c1088348a68f1a147bd534585fe072c13d53438e8e1d442f6534184f2201c0e582bf06014cfe4368890a67b1adc35e85eca677075c12a533984be0a3a95cc4450a8d1ae635c86bf0bd9479e1ec91e6926b1e6449a520187564802781c46b2571229623288a48c031804781404188ea0102490c05712414b0639392c0a4270f6490953378be64aea973c5ff25cd444e0319112a31b08a48c651ed877647b228ac4810a29461e03c91869117104c445488988262222252c4130949221e2098886a64b166c99251db87aa476a99ac59f09814c0e1df9302a5f716ac97d51178086445a96dc63925b5472603791c8a42f163490b51158c6a445289cc47722714cce0398f8a9c5f015c717513f810244fa474c06d11d142867fc90a0a63316b498c43838c220e0a716c0591c59472e12391ca9293020c4a450d980b24362998c79b078a1edc35086910b0e13742f6532f87b63f547e8859b264a064c39881590a894cb61f686cf040e4022995c15303114b06161815525814ca64a29327902e4172992c3db0f7d4c8e1018f8ca3b7165c8ed53218e8e1d44952531f8b420fa43e9531d87520fd298dc59b1faa3f440c983170f7d4c661f5811303494c5e25d85870c7e14d422b53158b2616da989c1550e4e142a891d12309554c460698188a61f1b0c3f09094807305cc01c45258a4a064a2becfd10f821ef42be831b11094c361ac8378a6171a94257491f87aa247a984c5b7260f41d43df51cf87ca473a982c5af07de1f4a981c7210f614c063609094a5ff0e741c881d7051d47a615a82b9016647a28efc3bb23be0c0297ec3bb06e6075c8ef91eca5f71b343a487cea5df4bbc26052f980ae43a490552f78d4a407297ac6c70bd94bce2d881b8a5e320640ca52ef9eb601f425d52ed87da1b0c3e8514b8e92452a801c3ef20050c3618682a08707014414581f08657183495f432986560e0c19445c980c21722975d1110b4a18248288548884f010c3008426a0ab01cc82a52e99b8639cc1158e68a5cf0b840ea52dda0364b728d5c429094507f68d581fca5cb1c7c3d952e380ee028a970c0710979434e01090d2a5bf037435352dd8bea109296dc6750f8a1ba436a5025a04a1ea280bd0170f514b6603d84bca5af0d9c0bd52d580a2184414581eca59701c4965408b88b2022a969c59b03294b467eb83f8a16f020c85b52cf91260fd2966c86b112d4b2e03b84bca20f119c88352c98c0a19ba963c41909754b16082812ea5871c5438451e18b364782960c36706054a5602a9294a09f413c95d52bf8cea433295ec4170832127a95dc61f0ca14ae6031822d011d4ade3bd87810f654ad622c8090a56716541be515980be4562958c63704314abe297834aa55b106426152ab883212f2954c3cd07f14a9e04f824e91c70efc4714e378c86020c71b52a58d1a1a5c2f652a3883610642a152018b164802950c7ed24494a7e2d4875302e6151294ec3f9112b21f444a529b8f42161a94cc1c7038a0aca94bc16b02e200b294ac2fd24e54a4e13282b8a523105c254472b8d2a1a2c2f6471b8e361cac2f6528fa51612a2946c1891fce12b232cc65908961262945c6131fce10dc944c0db03110df60ca8281a05a16da13dc28106fa09ea943cfd11faa0f6c92381950d52038426152858b4a130a941c4d70b4a11142b090f50a861cc40ac90f6a5033ea470b84611f7149fe23984711c3d49f67d78e0b08fe3ed293dc7ef0e3e49da93cc203056d49de1e287b2a4eb0ea491352738c2a07c2938c5a508a2130a937c6d3056d49b61f682bb8e96169c3e942b785760e6415b526b820a1b1415c52698fc21d2c81152678e9643e2932c07d08ad498e34d84a8a4c3080c1a6525f8406497689482b4a4b70fb43ea525987fa1efa92bc86d054149563208216a4a7114425e5251877240720cbc59b07b61cec0cb524f80f60852926d175097d492e29f894906914926357924787b6166c3e05245817609da921c61103d944ae2ee912aa2f709648bd5241827248fe38184e2832f05843e18fd3032d48f6070903ea47722144338278a47321cc15252378b5641fa91ac07f042948ce7728f7b246318440f54873909a21ca917c5750f51)))) (q (q (ReplayFast.packedGroup 6 0x16a43338569088a128424c804d014201cc0879471a1fe150aa37c117169e2dc459291db03ea2e74a3780a9171602246f5546f8ad23c34a36d2552042085403f8546a8d7045ca3281b8a8d3408492784bea8cf377c1128e1ea8cb4e845d454638fc24feaa1ac1b9022e02a45a78b71164a2ea45c581f5286a02246f1544d858650447f8879f289951865b88359164924062d783ef1201517e449905ca8bb0b1409a82fea8b70eac3d354598eba1f5aa2bc6c10fad515639087ed24ed48e63579238a8a71b1481754518d3a1fb4981542f8d5250baa27ce4d023239e2a26c2c31fe20f943d09348a897032c7fb54498b4a25229f1d3e304ed511e31c875ea88b075c14854438cce1282839c6cf20e5510639281df060950fe34f8290a87b1c643c7541da4ea0ea4434941ca43f1b44016918f243d50ee133867aa7e74fcc17f457b8d8e19ea18ccfd501d20c642bd8194a8733fd483d543783ba0bfa9ecc1cb0601240648093d9271150d61f785af23f624049c453fb8d824feaa19c5ab098150c634d901ca85f0384260542d8b561b04977542b84060d22a14c2650745509e22284bea84b4c94a11cfd30325474699291d1032550862d686c52835507e29584b0a83b224c1fd541b82261302a0cc1c92769505e12f83ed0d864bb49d38641201148f6923923d25a540a63699028a82b0e5c17f54138f42098c1d15411877607943928300863306047ea886d06322212a07c6a9281b038471253998b364e62a05c57d054550268ef84c091374c6c44d5407888a128297fc3bb03ae4bfaa02c74d27a5500e342825904f11f1e3e38c54a8030b1c38c8302a7ff0eec1d182ff03c6435a9fec1e50e4a0c129fdc5ab0fa94fe638591eca7ef1f8483651df821e477a97fc2ff060a4bfc385867d0f494fd633481d704994c5e260810f262d4fce15f8884a7e30f5c0ca53ef9fb61ea28c7c111231d4fb61628feea7d70a841c5832ca79304349e453e985062dfa9f3c15125114f96735924f1e194f8e0e582fea7c303a41eb936a850706e45d493a105054f7603f8218a7630f2c82e825924ae22429d5c14b02a200b29bbc3e90586199c3f0907920da1d349d8908f0d6a1aec98283490696434c866802b02f14ae67eb83faa1bf0ef486f4a9f87960f345df48fd87760e74176828c901b116480585ef0c2210ac302880c8f93251440b905d169d1f1e0748bdc850723f49bf8b6117520a0c9bb8a9f27561f243e3874b0ec21da43a6876b07564e7c1fd8897106e1d0c3ce81b912024ae41268253010e02649ee8587077a4d3418193df8296138a9eec391058a0bb40be900301c24f5609093d18176062295cc79d25720ef49d9c3011c5a4efc1d185d30c2209ac06684b0a5731e743a1874b058a4ae4182858702aa138a95cc2c51c5a0bb4287933e953f4eac3e487c70ec21da43b58a9ea3bf04240164901a1b6240403d9002953f4eac3a691df07761e747ff8a9ea3bf075c12682550132240254fc7430e922a7c8ef936503c60794131914b21a6028495e4a9f8f3a1a8c34993d0945b19b474d434387d20d0a3e5c56925710a0e9bf8b6117521e7454f87c50f960a0c2ea86630e4a1e3c2b4856f0856161c25484e30c2204e418244fd83e64182141cba916c24dfc47e8a9f0f961f343e286a907561e74141900b145a4e7c1fd8897102a13f49d986470cda1b848fd8685184230b49ea8be8a7670eac9cf83fb11263f6c9e1879d0f1e15a42b781b927664f6412993db892612a29ecc1d3120201fc0d253b3a7664f5e1de93bea7670b1c162933f89c6161a27ec3ab273e0fec4498fdb112221b461c8c5509fa4eec12c82a503e603849eb866d04a61e3c24684bc945b1aa4161834903e6071431e84fd145a0ef4181917d830612ba516c3ab0e324f0c4a2881720ba28b42f6867922f913f661c8c550796096482e933f05450a0e3e587cd0f8a1e7427e83ab273e0fec4498fdb27b20a0c1dd93cb0517037c146428387761e74141828505164ecc1d14283a6ca0a0c25753d98e161e949e0c67d26cd13f61dd82c306960d2431e807f0432075c8f682ff0eee04d43368255013a0e8c86b841b0832150427e53bb8e161c9c3d3858d196d2a7e22c8a9f0bde198c39293bb174a2cec3428f7b0856184440653bb83ca1a8c9a74a9fa782402c0dc83ef260a41e431c8a9f1ef61a1436393ba953f1b1c54f53d798aa323460c93d583ea0d6478653c1a78206e29e9c5ab0fa54f061dd879d07de4c147ff90790c721b1c4dd85ec91fb4f045d48b6126fe43e447e81b8a7a33fd48a553cf873a0e4c10e53cd973a058458648fd98521d848d283ed022623f498c53cb873a0e4c18053c9820e00b247ec2b9056e0e741c988fd06054f0e385872727854f1e2c687a88a731e740d285390b0d4f161638708a7871e943d386850b1a30ca9e0c6d317514efe180830300aa07b29dec815112d4eee50d8a1d0bd920367728f3f1e923dcc88b8043045e20329dcc3bd1ffd2a7e54f8aa10bd941e6163871920f14ede36981b920530fb481451a58e9646929dac2c500590a5612f83bb01be3fbc14a93b385da06229d8c7250f154ebe1dd8fef1ffe0b1c2f6431985420c640c753ad8b1a3f6c3d553aba71206e2859c3bd1ffe3fd485985eca6eb4b54183475b8eb64dd29d1c205021a0ada9bfcba916c2) (q (ReplayFast.packedGroup 6 0x166429253ed8d8e4fb28fad4b11db647d46fa54b1a96208ac1188ec4a9a701dc24c5393833a05bc0b49392a9a302e4368802d04260af2a67c5ad1fe950e63cd9305212a16bc31c9438a947528c5a74217842e53363908ffaa997434c81b54c9a2be531aa3ecef928fa0282a63cdfd1e3e088c77254b19bae08946f054918fea1a74912547f8776078ca46542587c61032a11c63d0da94ff63909276a7db1b3438d53e58b360f6c161834929360a5639881592849085e14a821707be4e2e1f59164a703032c05c51fd8d52491a10bd491052a100414a8399072e0eec8fe829507ba4e2c0f98217249e4e0431b83dd07c22c949f28b4ea7170a541cc8397077647f414a83dd27162dc29e2c4dd0e8a1c649e253af8cf617b29c5cb25052a10149c551fd83ae51fa3a8c3db0b36508c9234295a9220dc43a881c5052a097c9d781d71fee08144dd91fca75f0a543a881c529620a540d4875122ea097c9fe93ed04364e9c01086cb275d4ff61dd81e527fa521e0c1828ca75f4ebc86653ed877610343fc81c504be177c3688641290e409c8c782c502964fb418185850b061ddc0a0854102f552c64dd944ca91701fc98c54878bb617441dd94868ea3522c3a8836329620a52a62c45f1c1952c680486d329611d4614a948b077610343f28751296352c45d44fd387b63f4aa58cb7129622c323a8c2c306921d44a4d54b9896e151aa58c3d31fa5526e1618346a9170a5412f948a852b0a54a5c94c516fe0dbc1b1924f29362d3c20594b11cf1531614a94c516fd4e36039938ca98b52e4205836306de53129c5d38b169d53165928b4f27162dc2a27d44f1bf9530e02380a0a9730a54a5c8b7ea983477c77f4e218b5612f26e1cdc31c42047c73753e5a9624f92a5fc6eb097d52f666a8d510466356a6e0cdc31b82046c6f853e59b864f941198e729cd301cc0bb4e399bc239a408c8e38a977354469d822719a91d4616183bb28221d443a987470ec20c0c7c5941321a552e65a781a9077610343fc87e517522c34a5bcc51174952d631987d6a96742647ad8292a96303a458654af888a52b62d284baa8cf519c6f454ab8d5212faa54c3d92407480c58654a780e202840098114a94b527c5a783d12945527ea4f8c46a9472e94586920317514bd62d592fb25ea1f52a50c59907b6476c0b09422a93f32345e48c9118a30f5c9014c4d98a23a14626549d85da0e8aa4dc215249e01fc77f54998776078c0a882fea92f0b0c3a68348a92b1aa43ea51fd81b247f2a49c07302f9524614a8b7ea91f21f4194548d808e0a32a45c1130565522603c9098a90f078c14792df05193f4e12f82b3201203843548fd325a552169018cc6a90701cc77c801502f9520603a8f0aa75f1e7c9d751fd8776060c06593b505fd0cb68fe832ca8ff0bfc0c18ff6a8f739046f981191ce151be22c8650a8d70954126807521b94ffe12a824d02cf01d40b352038d5e4e647e9cfd3248d35e60b79202852b0fcc14a8ba686871d349824295852a0f3c1d58d7906a60fe41a1811706ce26dc9ff81b89af30d0c97f8d78a6c34d844a252ff83ae097c1dd828a9af30d0c6bc9461137626dca264d7987560a541e792ff07f61ee43fe83430776045c6bc81b91fe20fac7ff93ff91223f4412f83bb13762dc48ed935501be044c98c8b9d02a202e494b4295a7fe0dcc9ff835305294ffe1a1825f27fe037c7fb53ff86860a54a3089bb1fe251343ce8aa2852b4bfc08b82d105060d0c1bc8897102a2e945928ba917161e741f682950c9213243e4c67d0dc90d0e3e48373068547b620e84f286871f241d5834325fe0f3c1fd889110da0d9c8f653799bfa4e0478f51ed969e2e945928b7128d61abc0fa93789fd7165c90947c9822e4bfc1d58343079e0fec4498fdb0f721ff4a3783bb1ad63cfc0dc946113760f9c1618fff074650441319343069605bc0b493ff02a2435a1a1c3bb05a2045c14183431fd60b0c1b291ed07561f2438587a50cfa037c9464feb8686075c1d5939f28f60d4c1fd88931fb63faaa3dc34306e64e7c1d583f511263f6c1a1946f83ae3faa8b2c11703713fae06f9357172a16343d487a70cfa1c2c9e58fea8687045c168828325fe45941a9946105865044161811701522e945928ba917160fa43a680890c920d0c1a48df50c7a19ba8b2c11725fe51bc1b382c31e7e35443fe81b907d21d342d787d706960d2431e816f22c951be97f8379112e219408b82d1050608d65a78ba5164a2dc45c581f50112192411a546b87760a2c17a9354a86b045ca1a52ff822e4bfc12f945383720faca29544b81b20a3297fd2ff174d51163a993f582e60d2a97fc3ab28d6075c1b9866927ea095403a87c9038a511497f903702a2052c2ef802d21ae512aa22c365058647b438587a50cfa037ca22546b87560eeca35947b079e0fec44888931faa3f6c9608367169e4e6416183bb136e2e542c687a70e160c0418181e3029626ec58691df07ce16b4a37547d80e23bfaa3dd46b175251e636093f6a8af16941f4875d28ad51be0d2816f030600b486b80b8a8d70eac9cf946107ea22447ea8fd128d651bca3a8b24a8d347eca345475822e2d3c5b8939903ea476c5868b9d28e602a45c5808928ea37a4a3bd1fb2042493c94254758f0a51b46f0546fa8d64e7c1d5946107ea22447e8946ea8e7) (ReplayFast.packedGroup 6 0x1ea47e888690cfa1f049f184af0d520b1406d94089bc716b41ec825907621e5c65c80e116fe41749d88891112615f443486a927c612ec1cf82c7058a138c4894cb98b5a0ec412c8797034a32e443393e3097a0b149f94bd38e161c9c3d38a5d8b1a2e5218cc53904b20ec410b8de314ba2944527831894bb16a41ec83b104b21e5c10b8bd301c2297482e93b11122224c2be88690d524f8c96381c9063129765308a5d06312f4e2d4825907621e5c10b8bd29bc71c2c3938de318f6321c906905c9bc71ddc3b085a9077a378c0cc85452546161426f8fff27ce53026f1c5a90f2e2f4e5e9905d1972224250dc539031e2d3ca6f81a9143529f64a28a7d102e2f7ea7b8c7a94370e5c6658bdf1435332e39390de9437067c0d183970762096450d8c7b149e417495592cd27c5286e1cd8397076209643cb8a7d143632e443393e29973502c64ec6a90981286e385871914361e9a53ec939128a3f4440b91db29ee327250dc58d1fea29f450d4be18e4e495a5efc2590762085c0cf879717a641744488bdf0d52502c5288a4f29c60c625efc19f034613025e9ca6114ba4aac18c494fa602459c17f44fda1fe152a18cd3c50b520c64374949486330ef425784a903060c14a5b8e2c831f14e41de821719961ff461090b3296a246c1d8831905860f7496084fd17c2332465c86850b1a1ea449c89411faa21ac0c794030e164f6227ec31907620964a5a8de317ba2f4c34286af0b1a13f449c87a886330c64a4f491ba96a2f7a18cc259296a0ef41d8891b17c2332418c868510ce24e491387a9017616349c28cb892370ec43cb825923a22f7434286af2816246c49c82a50f5221c42ba894f242547460c080e927324784423884b100e21c418d82a0a167332c62c8bbf07b6528a665c117199606e26f1c0e91bc51eae2cd83db0f55332e3fc85388f573f547e891d08a730ef43d5879d0a7248949d683ef212a3ffc33a94388a732e9c3d58ccb22ca4254982863907de16bc3ce83bd0d8e42cc2ea85870a720b0c847930102aa4f7a29cc1170f561ee466582d10a720a0c8b29095260a18e49a381df0cca53fa9a3d46128694c0617f86150605407e38587928a731eac10b8ccb203e4eb484a930507de16bc6188a5d14c21e74980900b0baa183430883050b0e05440aa814b09c6477c29c5301994a4d1c651501f99961eac98091648f574ff43d54c9787ce0d223d5cba9169e0f643cc87ab042e332c1de93b31ace325c59d825907520fec4488893110a21a415f901e992f32946188ca30d5e325c7c48f7ca7674eb43d594dd042e4ecc79f53e3877a407e18093e30396407c25753b3877a26ec4db94d728c235ac16183e7276553766658b7ea9af16b41de86690f2652dc0a881550296060c8ef84af095612f4243920aa96f16b418283032882077416382c5267a50229f9c08102f91eae5d487ab174d4f8e1de80bb03064f8a50dc4c10d6e535a3d5c21719964eb45a78a1b07621c943d58c9719464eec7f694f6992f1a143578f7b20163df23d5c70b07621eac64b94f711263f6ca1287a4992f0ef45308a5d031205440a594ea8f570ec41ec879904b21c2c1de80bb03061eaca7b8891112621a47ed82770f4e072c2bc93f28f571c9c385825914c2297464b858d0f5619f4a7d47ab876209f487887aa94371c2c1de8c311876287450d8c3d07960eac82e889111263f447ed87a70f4a15d42c6867d0b5a1f0461986a9270a055426084a901b606648ef84f91dd135e61f38d78a84b19f4257535f85864d7a9f6c38d27314eb66659164a68353dc906c58d2419332e1de8ccb0f3649dc9a083e31ffe1e6c8c193eca68306a45868b4f268252dc5d45341877a50c4665c3bd284a332a91cc0e9247113f6a5a87971fa221b4a0587bd0546527c39884fca4af05547ef5239a4724e620c7c3b101d209649cc8195031e33242ba81590d0a526c3d581f324ae24e2665cccb03522d3c922d4b529453086a6e8c209997332c922438d909a0e32922c1a9161a491433e94df275a06a49a054fd860218449df534183020ef45d38b4f17521e5c1d88259296a4e64423886926814916a6f93ad03520ef45d38b4f17522c343cb83b104b252d49cc8181108e21a440382bf0602072c92284aea75b332ca7e867d169e06a4a6f94b50e162e9c5d48b0d07624e643938847275a2e52a7fc24d04aa01d481b54fd937626dca7d40b5816a0e8aa7dc727077a538c3778667251d53e60f98348a9cf1844805491b8d0a219c48d94e6a8170f64436940aa9ef0f3c1fd54f580f205daa79c25904ed3f7e2b18fde986b3fac7428c34a9e301c405054ef8e9a0d2aa76c2bf058622141e88c7aa9cb1aa49fb52ab8b5a4aaca7254eba3be53929fac2c327e953a61ec86af0549539e47f811b0dc553962d684c129c71c9438c933ca9c342dc25f54df842e2ceaa4ad2a5290b113c25d4c9187a20f6464853fb87ae3f544368195054a163ca4a43199faa0c649cc8c90a7db1f7c9f6923699970f8c9fd4bdf999652145ef54dd987a2edc6288c389bc74f949cc81f31bc5536e33486f8861b211c425880710e20c32a6cc22f1e2952d61eb83d917c1379e1f194b49bc721cc1504dd59bc637541178de6a9af130435e85ed254a184c25454d58b0a1422a5ac7e927f552c631894b48a1b106c20b850c8a4b))) (q (ReplayFast.packedGroup 6 0x9c08b930f037109ee4f380bd004e459413d86c50d7d23e647c87c08d7f26ec1de830103860c0c0a58151004e4f2494982b7291600b213dc027077a279c392871904f61afc4dd827fa27626dc2f6427b8e321c9438580bd22ca332c01383bd13ce44ec10b8a510eea2cec1d8827b14c22a9c9a08a8084f70ec401389e7056a0ef489d85ed143a0bfc5db81cb04f6095c37981890cfa02ec13f4a1d856a054450e4bb7877a085c17f82f100a20622528c9bb056a1c6439285ed0cae1bda50ec14b27924a4c15b82130059279e05e938b004d02f605e8ba6923b099405c42b5838e071415a40bd804e0ef41ef80bd058644ec20681a9042e1fe43f2891d06060c040a8814b030629441888217004e279c1618301038644ec50e8685176e00b41328dc107464d2461ec6111abd2ede107869900f20ada4f3c2c30bae279c5538e3f277d2a868c7915a94a3070c1618027042e045c5508cc917ba4f94107820322de00b460c8e9b297a50a250ec027042e28745db8c3d231e42cc9f2491d85861d841a481c513764c5a05ec0bd174d21e687887a490bb1a145d24855877a4e140aa894e86bb491c1ed859b10f10c661188dea85e30bfc98081ec84ff1e94878827e84f70ef46e082b5040e17b205ec02707be0ef420682170ff202f4178831903920e7416382c504f60d740a88183137614368c782b30172488a1aec027288226ec96d427b842e009c1ef83bd081a1fe4a6f80bd05e22e9418c82c5073e0e740e4827b02a2060c1ae84b91fea463a1aec2b3182e01d405a427b8d0a0f7c1de83050312072c35480bb19124b5413d81ed10d2175c48e918f0dc60acc60b8e7500ea04746fb4319877a0c0c18081830623539c25742f1817a537c01383df077a10343fc81a9042e0bc40e4839d058a0ae415a807b20662e943428311274e0c640a88183231e105c2eb85e50d4e12c218cc685004e0f7c1d883bd060a072c0ee835d12820c649c2850d23d10d7643593d104f50c663d4858d03122a048f443118ba2176c32086a71ef23ce4758831716e10bc605e802707be0ef420687f9042e44ec1818301030612bc177c6110d4d02f6a6f83b1004e0f7c1de840d0fca1fe43cb81a9042e1c943b087770eea294449c8941128a20dc435881526f21a1405e82f105de0c44354900b0dc21b8c79c8f791d123b74264909b045e17dc8274311873a0ef4013821705720ad4070807b20660c4412a808727a90c4615a93a722ea176c2a386a71eca3ce47bc885d1d6102f61ef83f3077a0b4418c913b0d4e35746af8e451e723de47b683a3017a095c13c822f0bee075442a888306ba0c3c188888ca6f33234664925717b94d1e10382b6a68b1cec3e1531785861c9438c9348a2771e8489d52db8d961b442f652ab873e3a12951c4d70ac210a428352798bb61a9a92bcfd123fa1e641e981811faa3f449698dc301c2221412b82b8a48b05bc0b4802ca44f0e74906c1132632459e60b807f0565456e15b90b3a526083c0164e3f84064f926f1d323033249e26e1c3d50b364c9418e81929b831e7c9ce4c89809e01441824c1785720acc5efc63d0435063e05b915a804f063c1758026816b37046e18119023a38fa013c02706ce2d3c0c78217016a1c8493b87ed167632446448ba893ff4894a1c867521290bae39087d924ed02d60c783bf0f36009c10b84010816489493b82f905d602d40c4418f804e0d9c0c749fd83522dfa432d38d014508d61de93e6831f2e9c0c781a9004e0dcc4fe87b906a60b449bf8b7f07564e7c1fa889710ca519411a49fd831e06a40138bdf0ffa1e0c5d38b4f042e009c1b98b3b04b232441a987970762378c6008c1d13fe2ff44fe83f511223f44a0585ad23b61aa460b86f309764f1422792a49bc7085c0138373169e2cec1d88c9106a62dfc5d483f511223f547e8947497bf2e9c0138373164a2f7c5b84c87a2de530c0c44bdf842e063c0d4802706e62d3c59d81f516fe4ec49bc8539823a3d820c7c027022e0dc40dc4027831e009c3ec853894bb137c2c340f5877a0544a1b4027831e0ef439087b70a721fb410b8bdf0f36321c16183e729fa0c041d18fff03be1a441358027016e4d0c52e80f5069532e61fe8c7a990f2d3ca6f8c911752063c29c87ed190e32263cc825916fe2e945b883a918f61abca058890990f06a45efc11717be06e263dc3a907f52f7e5a7818f0a721fd43ef924494bb19dc89592db219a44a2433c72d21bd0c661de80bb03064d120c7cba706322d3c0c794df174a1a141d882590f2e0ef452e938519962f7c05d87a911fe15e4433886928be53b252ec319169e063ca6f8ba50d0a0ec45ef8a5d0f512f7e4a2881720ba2dfa3f4c66d0145063e0c787e50a710c665d38539031e1fa43dc82d1022e4fa418c85af0f3a1b0498b9388863314e43f49164831f14e40c7831903521ff25e9c1c303920c02528d3c327750c665d38ba90a72063c18c82c3077a294418183010296060c5e9810f0212414c2554bd38b5a130453ec6e9095d29461f382c30ec20d2c1a48199038a4aaa50dc3e728890c660c78b4f29be06a450d825907620ef418c8a7d0b5a2f4c528938502aa437c05d830503920e7c16281cb00a23fd413b91df10d232e44498bde94a316b41d88a7d07b209646f18c7b14a2293c6438c8920ba16342cb88911126) (q (ReplayFast.packedGroup 6 0x1cc48e8949f07ba0da4150540384b20ec43cb8869100e0b4ca0142a1908e212c4038871057e53e415054d5a13a1cba97bcaa71d0a00b4815843329a922561e192f6864b0b041e49227112a0c92a25c1d92895546e7eb9226aa330db41a45517827a161a91ec355247918663918618aa2b009400f8114aa270fa42d5950f0d8e1f5a9d6d3ad0745447e3a5911eaa231d343eb489d87a216bc1f7879d212a4c143548731113a056480180e1054a095c1d193ad0b0d47661e891d8aa1f16ac2f6875b0d9a1f5aa1bc3e30fca50da383c70709be0b3aa86c355244d542e1658348aa13080c1f28fd285cb0b041725507855e0814a75802caa0b080c1f2900891f30f3c47c550389c21c22a80c11f1ec153ee1f5811325311fa63f4824aa9db35ac7ff54eb8f3e0b341d145e98bd200ac167520d9faa3f4490654e785824e723ddc6a90f75537e33691ab8ade46aa9a2c5972689537616494c0a9af1c348a154cf8386071412654b78fe2528e1b5840ca92b1fc4a1b548b83b2037414854758ff250daa38c5d10da95196164834aa23f158c88f54618d5e3df2660ccc923b6330263bc027178a511463b545f84e62212a2cd4352295514e1aa8c8ca4e709349398252a88b0f3c2cd8fd907f603844488fd51fa2064c99292472883056439886a91d9150e61ef943786ea1032a1ac6a10e3a1ebaa14c3e928b1002e80e87b30d221a84005540987ba0da4206523987ae48e2a02c6350bd94fbe34d84aea7d31c7c3d74c919922311c1ea8c58a7cf19b4129525d87ca080c1b493e7109a254499292470e621aa492e53e786d20f6c2cd902f032603840ac93d1a7a2473a9f2d05d1fb2224c2ba93eea7c71f943e953df978a0d545e453d987d250129eac1f301c20aca9e8c39d26454f0e1f4874d0fca4f4a9ddc7e106854ece2a6850ea75b136c26c82cea63b0f2498e418f8556063a939c04b24e54e9e101912924c206648e7539d90f6221412b93190226056415981f306454e363f28c28a71715bc3c9432787aa1cec19391da911b22344a287a4a6ff0cec159537b859617ee38b85faa6f339348798ee4a6b708c479b53419faa3f443d5839d24194b4e024947ca5574aac50d529d8c160a4230cc4310c3148f694e889ca44f0f241fc520d87b648f28adc3d326b538e61f5920c9c6308c47cb4a1d80b238c24f3c02716c1085e1ef840c8343005400e80a0833b009c63b8c5118e503d639185ec817b014481d4027817a0efc3cd8027022e456c0dc83eb1ffe085c0d082c306ca35e499183a301ea06740b482651fea00b2286c3a904f1068605e83bf13ce456c10b879b004e045c0dc83eb1ffe28740c48151029606841df8189029605443cd83eb1ffe38e41ce85ad1fea143271cc18906e60c040ef83eb263242949e290550169287605e89e722b6085c01381170372060c1df87b70f360fac7ff837328820c0c644839d058e0b140d082b90566533c95f46c98d924dea4f3c721017915f63358254842f02f4013811722b606e410b857d0e420d9c50e457d817a49343ec80270f360efc08b915b03720fac7ff8217244e06240a5815103421c8454093190b5a4834a3e8ff504ae0e744f3922300fe0bd43c18b7f056e47d471c83790d522fa460e8bfd11220ea43cc83cf0af9489e1df87210f6e045c0dc83eb244e060c9ba50b3822616b47fa92db21654a4e1d4827ca49b4ff405e515b86e2456a911c3bf29fa1eda35fc30300aa0c020d0c1a10d7d42967ff81130b5a3fd4852821ca2b7456c3f880bca3d3060c96a8304929f060c4a7515b804e0f7c05e83bf081942ce98c85ad0986161c29b8936a14b4b6c9a3509b8b360f6c0c9504f877e1cb43db503f87b64c6a817c3db25a53ac63d588909c8b1b142604de9845237a271fc257207d378e2d781131abb1b4c2604bb788961282553c265019a02e2138c2710f492a06a308b7e901b111429cc5a528e102f605e8367017a14e43b6802721f202f429c880d06e6045c0dc80270ffa044c177c6c505dd14e640681170372009c54081130a7239e2540c0bd101a045c0dc80271bfa4c641b981992292298673c8e4d02363d8242ec6a901c20ada406c37101791b3e36282b685df493415b427b8852142205ecba7017a09ec0138217022e0bbc0dc8a1d10ba1e742d78ff5022e06e41618a1d0d9e203250ec6cf05860a0c1de830302a2052c0c189e70bae4efc9918199033a473c1d08ff493cf00b49e4891c90bb0b0c36783ab0e16217455383cf29ee22444498fd11fb61e9c2ba858d0f822a043548de310a92176161880d877a0f9489d93168d9f0f940e292990332526a177c0bd16fd0a0e0b7869884f709ec5d3427f8ffa3cfa13dc9e7017a009c08b827f037209ec369839d205e009a13dc0bd13ce09ec13f81170372537c10b802716fe0e7416887fd10ba3cfca30823505060ae4a73900b101a181485242838342287213fc27b13ce02f41de8027042e0b4408b913b03722dfc13f8303060205440a5818303862cec1778a6110ba1ee42d782831fea21949e480b484ff085c01383bd2276294459d8a6110ba16bc7fa8bb70d9e1c9438c827e976f42543b0938890bb1ff442e8f7a94c321746af4a518c1a1a9a13dc27b073a02f4013811728a52876162839f039208d435fcff52791079e0a881e7060909ee5d380bd04f6) (ReplayFast.packedGroup 6 0x6741e783fb112e2054448811707e6009c13783c524ee48943d892e50e3a1c5477280e717d20d6c79f877d1ee608941188f1f1bfa01d464340e784e619f408b8d6b039a039c5f58bc5037130661f2934081cf21b47e887990d5e0964a0580e684e730640e68c3884df0e9c1e783fb11261e640138c8d1676359c1378c1b039a3b94919937923aa474c1398f7f1d160b64403426f9fb6359c34292330f4a0b841528e8b04de060c7264c8d804e306461c81cd1dca31de91890f321b212c2626cc4d13cd317e0e68ee4989b06740138c4d1802328c61881cd246619f43429225194931366268b3b033a009c0e6937901760edc0c491d31dc931360ce8b24911b0eb413782dd05a622323d8d1d524621ec2616d16f009200740ab48f387ba528a2f4c3b925c90a2e14f8f1e833b087c5d4828b07e6009c08b819d11e617a43cd83c524ee1c7438a81b907d64c64852813b0e012f161f58fff216517a6479819d05160fcc0138117178a30b46b581b904be0f04a7d83eb074617a498c811302760acc15c82cf01be4d545539507186701541464c2d879e05fc1fd8891185a4f7c98d8b70985b0f3c0bf83fb11263f6c4488fd1186630b41aa8b70978b0a2c1f988f3033a0f3c3cc8027022e0de46b58d671122224c0dc887707d62f141e0825f07460afc6268c7518be0eac9ce4c4d84be0e9c62b4bc587e631341e7837911223f4408b81b907d6224c7ed8d670f32009c0bf8c2d29ce2f146474c4d804e31cc64683a7244e22444498fd11fb631346604c718b4a4cba626c02718e6331c90b8c4d196d315e1e080df26aa0a340a181cb05c531366b58e8498830c840c94c2d948228f463a8c5f184e476c98c81130d0a31c40b581710f521634637856325ed2f161f58fdb079e1e64616868502261ea43d285750af20a9471f87c091e7067414588f3178a30ee08b83f3037130d61648bdc978b49dc38a871d07ca1e6c1e28fff25ca42ca479c19d04060db4145802711e631d41d594f718ee224498c8fd102e631c42cb92190e624e9a479c28b033a080c1e783a707f651144488fd1161a0db49d387310ea61efc2cb8b9c8f7b05cc98c419d8516009c0ce8bc524ee48943de8353186630d43578f7d0cea1b54a11865d112a49ca3decb4f051606745e29277174a0de444b881511223f441e792250cfa1c5438e879b022e1abc90986e30f7a163c2648ff51efa19d495f86d51e3e18ec7a988f31d6e240c25e4c3598820d546234c33a8a631ca5e2c28b033a009c61a8353174a2e9c1d594f71122224c7ed8b4f1fa20eac1e78c330782037c5e29354986b0a2c6b5819d004e0de444888931fa23f6c61a8c4118ae311c90b91db189930d6013828b033a0de444888931fb648bc7e892130b1e15d46198c3b18ea0eac61a4c3b86f222447e892130aea163c4498fdb074e30d61e08d6b004e4d5406f8587186a19f43d48ba6986b04e4a4584b109f6055a619c6af1efa3f446b5817f19923dec61a86851866309a61ac799191e30ec12c940a98671a1490b8c35186548be7e88d6b18e6331c646921719823a1465b4bc58d5e484c3de85750e621ea43d3867d0e1612c43c691330f1502160b88451010906761458bc50339039e12c80e6978b49dc38e83c507e6009c08b81b907ce53b444a8bc51376002a0cec36d0516067433e8027174a2e9c1d594f7252a22444498c411fa23f6c9179212833b0a2c1b68f7b033a009c5d28ba70d0a4a54613419d8782009c5d28ba7075653dc4488fd1252a290451e8c41033a3fac1f3935501be31c425881731436015ca6e529587562e94a7b88931fb622447e883cf242e246c5a78b951fd64aac5ce523987561ea2901c3a10b0d32463a28c90a1bb13742c350b58e8a13742a049fd8b4a12bc06d80cd252e27f41cd858709be477c929802c99231d3c95249fd8b5253040c187c789be05041cf85868a0718fc85a428b8516140c5bf46f184b20eb4403469d8d3e4d92281c3b72812009ca1c83750cd2140c93b92250d3a1f1c0c492950de11f1e33483830de3095412681670ded140e28186690d3e1be2281cba906ea0edc0d49409287232443348027161a166c4fe884d12a2140c3c587310f861aa437887c728d607c4008804b21ba094a3e3c5d10c2253fa281c3b7281250e40d48c91161a27f442689510b36009ca6d83b7281250e41ba86690f8e140c39785dd29fe0e0c94a81888a0719a41ba83b72872502437b86a90f861cc43c8850303120e0c9ff49fd99224e645a747c78ba21854a7f428b851627f43e3916497bb0db499147c7912a0f14a1c8c2117521f1c5a78bdd16193156009802302ad1f1e0138c73191a0b043e34c21878a0f74a5b4bdda472096459d47c78f32009c61c8c550f8e31cc5ee83ad04b252d4817818107192f161b6865d0416094c126804b03e10a2e4fe828b22c90a860709440852b0f9410183db0b364c8c14a834885170a841db8bc507be10345d4825f161a3f4c11b828a978b0edca0494a492372ea49018b4e85430edc150891b2872315a150c3b7287230843cb83b105422d3ca548ba8833b009c5e2819d1881243e7ed87a5054b21a440382d704f1039e3578feb0f7a0a8c15286e30dc2039c264890ea3a31a141d88fdb280615e43d44cc9a01619d4a3842a1999231543e38bdd07b64e648f082590302))))) (q (q (q (ReplayFast.packedGroup 6 0x43c0aa8ccb060a12a41629052a35b1d1c3c750b38ff212e434684b70dd216c41de82350952105c859877728864a3a25cc68d031e16c425c91ad0212043c0cf87270f0a4c4c1de8155270a106c2c2850f00a639b225cc5b1081606e434684b9096e1ba40cc876d0ef21e142a39443077a12bc984922f26f94e768fa82e91ab633549ccc22b1a754e3e20c93618b0612ea346c7f90d1a4bca0a7c015058a053c178468d821e04242d693610d1a067c39383bd19964e141ce839f19123fd47365385877a4e12751c4db1d454e0e2238644a6f311e47d353618d1a1e141de938502aa1c9c3c1850f094e1bca9aad41906011a366b4868ca68b3cd46f9822d1db12a262c58589151120fe1d594f68d1b20fc2d8868ca61314ac25452338aaa2b02346c7f9037208d42d69309258e1bcc0878235021250640cc819f02260ef4346920b270612ac80281830b0a05048ef81c324660bfa9a0c55315854cfe1de93ab03114cae32b86610eea1bb49df81c9073a4eba98dc3db2565181e303860b06014c2637684a925ef182421b4c9b8b16162464d50b38372043c85952d3879e424a955cb7b0a9e2df294ac3cf1acd49ce5cc854f1741432e2c58589173120fe41f866b0b620dcc3fc825304aa01ec0ee9273093a128420b90caa4e720fc335837304aa077c0ee825300f63b2c3fc86f30b62106425a84472196106434692a50a0650f2926c3dd07be408241fc83f0ff216c425d923d8b5a06e238dc3bf0e361eda502c5932611274650289fb13a252844fa522f858a48ba919c779060d48be1cf82c7267d20fe03e84190b6208d441f87f90f0a432e3bb90b392ba04240dc495d877a5064181830103864eaa41fc235077a111403e85b10cce1bcc2518497094e20fc0c4814b230e1fe420c81b9033e044ca6090b71ffe47d46738cd51aae047c4ae502d87b60f4c5bb4f29a1b61502790c1c3038a0942765c1c31d953c066ea897c81a303440164ea3858a3a8a77ec611228d37fe1e683fa8027004c00881149887310c7b18f131eaa37cc23f8dfe9943153c72347d7871e1f5a63ecc7d22b63282775c5ed1d9b00a40bb4ecb838a092a763cfb71f8a11b470a4dff84562ec23aac3e90eaa542a6f2c07700960292179d02d03250a062ca828103250ba617982e89bbb1e741618efc9bb316442db483f9c5a20fc2514dd59bba37946ec8225046237526f2cddd046608a46ea4dd99bb208ac7634ddd9bba3794110822d1ba9379679082231bfd37767758ecd044e37726edcf011bb608941188de49bb7376c1158eca9e033c0470d82231e513c568598f0d1e2a08cc6f050b3a16637d41148deaa16708ac1138f36a14b115c2ee84e2a0fb162ca2d5005877a39b67ff93b5074538fe7f683789ad31a7c9b34d6787564d84a2d4c43a5660df41eb83d31885331e1de85e327063702660c89118f532de1eb92b297730f2c82e8c7b177109ae2f1826a994b034c0dc437d8b2a0f341be4ca38b624592647c88f0b7514862c885208e2f006c9c740f58e2e03d2646c0d7095d310697d85ab18821a4483e4c41801651641c787d290df096415147c38366039c562427f8d5e166c0c082c107aa1e6437882591296211c13f4705840604141594309a00a1ea213fc86f0f86310415140e78e0a039c1f1827f0b561f4c64682bb061231cc75b4c8da7b2039a639d3cd16e1315e302900a989b0eac7ec4c398b92432c28a433da0d20cf2613c18309612f161b682032252473a520c61103e1246e7af8f11062a3cca44ec07f206d203e28c8e6c8e3b43640f8861109510cfe19f83a28e0b045c13f81b8868728eca7a427f81ce06a49268705068609fa382c0e7185206a492680e706864254407900303a63c7c75b891b13fe1c141e08b7f174e2d845b88b4f0756489c38e8891172a21b443d889c92370c4c5b8480f81ce0fbc15d83430e0a0f049269305212a18e42d7879d067e504c1d1825f21b63fd452081db0cca093c82a93548e0b06a492680e7212a1aa41a1891b2006038438283a51ad2359c6148b7f16c22dc459d8b4f273e0b0412c880e8e0b039c1a190951236400c0c7930507de1e742d7924d07461c1409f858694c31b7c7b049ff87de1e741e28fff13fd246e0cc891b030e298248dc0e712360fbc9269305067e42543ce83a30cf230a4135491b8036008c1f78343057605f219fc33f123529063a1914b21a600a40be4a3d879248f251dc023003a04524f3c4b70931248e0e48029003e05e41a8491b82761c1638282ce8e3b0eac1aa92171fda24ea193c161064d06761e0935481cf2ea44f3871d022e06e40ce889501cd1ffe1158f1e84ff0ddc5408f3e833b067438e80e7004e1ffc1f38377150209fa3ffc3c1022e037c9aa8e4d25a654046fe47b187820364995471d81ce2254073871d076a0f7c20681a906a62e9c12f8d6b07460afc1d78b0d241a21d462b471d83522e945a783d912351ab60c49161051909be1ea9344839f0f649cc40e7833a009c62680e718e62fcc0e78c75078a49dc91287b11dca18340138a410e2a09bc79f877d1ee6089478f92bf1efa09ce36e8f6084df009c51e8a41045e08847b98f1f0c6e002a0e7c3cf004e309c63d88931fb622447e883a917e628fc51d868524661ea43d281cf0aea163490c87c10df61aac35687ff12461c4a073cc4d074e) (ReplayFast.packedGroup 6 0x188c328406d80da147c221549f8c621bac33741fd8c4607f29bfc39d26fd525e98a87eb244d522e3578934a8e3132c0749470a8e70ec43429024a8e316542c592f0a8b316548125453a87618cc337521d877e48729f1c3e327c502f617b80bc9f8301cc8c449f593ea514c21c846328b127de06a84ac93eb3e947e0846f28b127ce4fa89f706aa27caa35c2211e3d3e1e3b487711e7d3e167c3845d1f0951667d7845d1f79514e7d9845b1f913e3e76b8f8f1d1b0b847464f3b9e7613a479754458e624962a21c2c31f9d49661e7859724b220faa20cded08ba37ba83ac5950b7241d4992543d972e2e942aa8b8ca877181430484a89cc3164c730540b80ea0862a04c9490ea645d29f4c0d7052142861d3868521414e9e3f79276a707164c1d583cf0b7223ac47688f71fa23f6c40b92190f4e0fe4398870b06a61e3a928c3ab0d0a47fc63d524f8fe249428d6c72123593d06371881511e132de34d8cb698831f646204ddb87721fd4a184c8f991e22622f4c7f10bd1331e1f687d0996f1fb49f44c438ade196c24c4c158d2219ea394c6a10e521eda5e9c07b256127461ec8a04858b0b1423c846d1e811afe0f481eb0022174410d44b98a9e2c220a7c14f01aa29f40a780d509721e0c0a786f30f0a1db43f693a70fc204bc08181050d3e0d9c1f88373249e03849c286f30cfa0d4c66386bf28861114251939b270638b45e98ddb13a24a925e9d2ab17a632da35fd38528121afc6218ddb0b12162c60a5409846a490a9cbc367292d4dde1b39376a69b1c9c9a64f03806a3c0a9aac3d3272d4b061de92c0a5cf00fc973528782162472166c2cd2a05492e365943aa37b08ac8de51e98b364a1a421c06f108540962c590249e4302049254dd5877a4eaca0c8306996f4aac900927293fb2de42aa8b7a8d7f47d49eb44b98d7e12e44fe86bf0dda4d9a4fec4970d7f27f437586e9029e1afc790825326a609540ee8dd501fe03ec0e9929105861adca719343267a540c0164829905228cc65b89ee905347e41ed83d913ad1afe4fe86eb029e20a46ea80ff01f612dc250849d077a1ddc20b8e2d0d7e4d52414c9fd0dd2053c6ea91e9105147e62c991f90b6d414e29890589bab053c624c0d5025d2f4e1e783cb079231224fecbd30832053c3f089fd0dda4ffc1de80d5046a04bc9c284ab031203fc07d920b029625749d5844502f2414c3b081c51d9637541a689d0a7ff16b408184c0a7af2c842aa8b1e93fb1bcc33486610eea195c4fe93d697a7053c25f83bd025206240a891e917a6510c9ff9403a41612aa9ffc14f097e04a425753f19c0e11c470d53df86024ed67f382fe99130ec43d34bd3829e32243bb80fb01fe04a41de818917a64eac9d7c417095547a6094938499131e040a784bf083204bc3798777191247a40628253010625729d3c1b3029d2f6e2c985950b222f6a9a8c58309794d060748cb695a7164c2ca8ad2a65701fc7c55313929212fa983c0e927e14af62c184c0a51f16942a152338b02130a82cc08108ad0bce17985b89e8f190c2f649fd839227f20a7c14f0b624162414c3bd251e12a4257852b105127f61ce82c7275d21569a08abe885f48cc55f414f829e12e495e42c59e8e11847a7414f8b5a0b144fe842f260e4af43758785097a158c4a48253077a2154960814f072e4fcc77f53099bea37b422f8deea60f10bc4fe82c5257a1bac362930720c64c2487f9312a61314fc9d38eff04a60e5c42a5307a57a1ba44fe82c50b5a0dcc25e84af083212a42188e2d03064c1a95ec2c521cd2b762e88456885f27f42d682c50e4e199c2b784a3085e055426086e9257a0c140e18e2d15ba094a95ec5ad0ade199c0aa84c1094610bc95e837326a24c1e39383bd26260c1c26c81c9267927f62d682c513fa1ba426051ad877e1eda730d3070b712b7625092bd0de6470ca7186b7219a46b481049fd93fa2b74334935304a60b142d88e61261215cc9e280390de6470c35e86b729954c2673085ad058a12f424384a8a3f347e447548d18b6e23442914e6193fa19a456e935304aa3b2c7309308a55b19a43794eef8b264862730c5ad09424af437986b729c6140c3c749fda76a0b144fe87770b5a39824fecadd058a16b41de92ad0de61af48e191fb1e2a1fe435493b50fda1f8499585ad12fa2cac77784bd083227f2777c59324e64aac1d583cf1ddd4cae7aa8f631be639c423f811d15b54ab633087750dd64efc95682c726554f361cb838f06014ed633391c30de62b7416293b50ed61ddc2b486bd23f616b49e684bca3f747ec10c83e702de3bfa9e6c5ad0832112435f895d279a02e41cc91290e2e3bfa9e6c3bd245e253a35fc3bd002e1afc0f382c726794ed633391c30de6128485b8f150cce128422284a31c5a4af41de85ad12fa538c9178300a74f408401c8948a73f164c1e783a9210d4df6030892c9ecb164c1e7908695bb1e143b6836706e61e0c3bc87f906a616b416287e126fa1aa436291fb15ba39862578183097a08d41de85ad083212a421b852b0bb20c1c4fe922e95bb116425194731c5a47d47308f551be63d947b18f691ce23c4c7b3811d00ba17e40ff8ae10e762b72730d2ab16560de41e785931cc14df63c186f2a16716ec346c7eb06f10b16162868d09731ba49b342c5a16612e434686e90b621fe439381b90212)) (q (ReplayFast.packedGroup 6 0x345c24393609a2f24ac29581fb143a4d5c7164d138b064b82416c0711059342e03b8d05891a029a093c127298533f62c18cf699f301a48334cf781ee12f2675c63126c1338e866936099bb339c96a8d5e99b3199c9cd4c8b9a7608a46a84c81981e301c3888bf098bb01548934c3d844e435211cc459047214ac495c1fb070508e60fd8239070712ac96a84a8847308e461e892b070644cc6aa8c5d19b6118c66e4c5d88ce11ac6ce4239987a24ac1c181fb0b0a317450e8e35047131761ca839f0b0a1c9c2858787060530f661e892b070629365268cde987b0e0c4958933a17e336c2368d8c925724ac0388583070612f2495c45903f63bc2421c8431256363c22d8d9c925711bc22e8d8c908735f46bf84631b050e0e22c838319aa171e0fd910c87070e0c299cd5b09ff070c3058808848b45d4957894883f707ec122823b0b8e14cc32194dd108613fc4998cde89ff11e427f484399ae361423f8d7e8b8f355c42182450476087c0e185c7125614cc321891129ba17bc6ad86df0c9e241c80d8c3d1aa514ce2998d54987b00dc84f492b987a14cc12281c31aaa24463d0879f08323d1a2e3c8430a66091411d87a10f3e070c30d94dd0b8e24446c88db5083218442f64911848a08ec421861b29ba171c30f85330f42160c0e18d551aca357c20c86110a05171e2e386df1ab5171e10f8d530b8e00dc212901b120e194c6ad453383f614cc66a485ba19a12ea299c2450476356c122821f0f421e7c236885b082e185c866853329f2194a452c6dd1ac1216e6a985f5006e087c49546898f3e1e7432083450ebd091669d81fb048a335228accdb08f6337227fc47119b50bd6a6e82f50be6358a17acd5708fe538c3274245848a0bd41c1c47f1aad0bd610f824505ea188c6a985f50ca200dc96e890685eb091442d821f0f42160c0e184170c2e0bd41c185031aca4cdc6b187791ad50e0e17a94dd00c2355427f8d6322420e0a27fc5f3266e359431c8d61114a355a1c1c6170f3e1e6c17b872f0a0a13fc67f85151ab10bd6a6e8061120a42a417a8d610c76419c6aa42f59aae1b744868823120e244403082f521b209b4344808d00620e0a344d0d904da047c1c1cce70706357c2f886710d110bd617a919119fd29be411890d0ca529366c884671b3d091642d82451ab524ce2398d9e925314448a9485b83f6094c32e81c30c1620244218d510f421e7ca6e85ed1aaa160c1cd879d073e161442d846112520d246b2866d14f2293418a873b1a9629c43c085409253216c23085850ed21d8c3b7866d0a0e29bc6d984e91b7d216e42d8d870ed2362a42dcd3f043e435443088b321d6360c3c08d8a908707ec66a48098f421e7c20c94048a6711b403191248a0300c40198ce2892f0c541908d1684871cec6bb8d490626348211cc23919ba363c2308d82847308e466b846b1af908e622e847719b107ee0fd8c810472090c823863f29ba38ca121c76b1ad508e624b8c8103f611641218239048e087c29988091a0a160c2c2854b0a56446c2728501108635dc6a48d211a1a216c6de4843872a0e7c18194b707360d1c4948d3d1a2e35b46808d750266210a494d4b71252344c6a08cfd1a8e0c5c28f82df18b924a618a89331a3e33e468c85f305be1bec49491349267228442f88e11266147c6ca885b1a0524ce18a879b20ee322c62e87410e1a342a404d4b708b2539ca658d8f0a5635b46a08d191b2e146c83b8d030a0a1e3a299c49703f6116402585830b0a01dc299854522ae461495e4533892e32040fd8243047201dc20c845900960e841cf858503864574051812b017200b409881410a66354c20784711a36350c6b78ceb19ee01ac45081bd007a02bc40445338c2e38ba24bc1fb08b2090c11c839b073e01cc24b853f069214cc298893322ae4af2719ce331b0611c46ce4e3388ea11ec6bf45339ab207ec640847b1aad125e64081fb048608e410f918d08b238cc682852b0a66140424b4e3387360e7c823834920aa463424b8d059a0a11942388d7c9a0b363422f8d7e892f52dc22c852b223613946aa84651b4a38cc6b784971a8634146d183150df6464c16f8928a08f411c8c654e7a9ce117c2348d82a9cf363c23a8d7ca31b4634a65c46908ca36728c6cd8f08f63632823d0470ed6366a823c4651aad38ce2f98da2990b01c48c24c81848e356a0fdc2471ab646341218239048e087c0fd46158ad2150224bcd4300de36320fdcfe507360e7c69d8d510c46228468a8e33120e406c30a83491aca0c54049913503f6019c6aa8cf5092e24ce24685311265125e025879d1ab2411c6a986170916152425b8c851ac21abc8318c81092e07c2823c0010096451482385fd19fe13946b182fd21c118566a88e33120e406c85487a10b06070ca738d5921a2355420c863f0a06537430886151aa6357ca658d62a9cf42a48dd90d11aa938ce31181c31c6546361218239048e087c0e189051ab634ec6a886231c6738cc6b194e71aca46343b28d58a31b188c7198d630f4246346a986530dfa18e4a7ccd6129db1b746ab54e78c4638cc6b186530ca217d46a994dd223635646ab88db29c71b746aa863b1ac153763d0879f0386105c30b85eca99717e42748420a96f18843118d40a96b1fe41b88216a95317d422f90eea94b18c431e824ea947145c31487408887) (q (ReplayFast.packedGroup 6 0x106420b8f9b19ca3ee26dac7eb07f136ce1f782ba9b231a6c91245f1883216ac2f8498d9bb648940d989bb0bbe26344e18959099619f42c791e70b56273a6c7d4150819363639087f124ed361e0698ffc9b071a6c9504d7f839a3b426bec79d2305352e20b8d4981aa12aa6a0c0d5270934fe06a81889a7b0f140c448f586c623d2277c3b309dd34de3908d21877e0c0a68cc2c307d253ba687c77b04a127e610192610ede09424d8c3ab241118061d78ff9242d177e3cd8ff489df0b0c1b1830288370b0c1b183dd068d0646070819080570f648fc40199fea106c20b8d8b01560e541cf802b003227e427284ef1362343c0ab8301015634dc20c8d9b082e362c2ef802106ce1e1c1b98db7043634643004d1b847a086a51bc3cf140927e620d89f90ade26a420c8d9b082e362c22d8da893f302ac69b8395073e177c01089b1146e0c041b3878706e636dc4fc821b1a3308946a549b1815634dc015801905a20b840ab8d0e8837105c6c5841b0a0e26c46d94d17883636fc2c34d099272485a678c8ed19db3f6c90b4ceb87d24e5a538c7311ddd29161b8840c9257105c93147fb8ff629142cf88430dd61712457c24703dd1fee3fd8419082e126c6758a450042006449547fb8b3e2914049841922fe1f8c3fd87ef0ed229e452b8a77115e12f40d583ab14e203844ee85971fb133ae2cf85e50bbe106425e8843020a1b54671c7e30b8929562d087dd0b89291620c8417093227d604989a893df47a4448485f93de03a451945338a663d322e3c59d0a85024e67585c708b2177c2eb8419082e27d442f8a4508c633c43c18f8519c619bc3ba821f04821da47d58f271f5a1bec0378092948b217c4fa8ceb0b8e11642ef85d70832105c6788f9b0f063e0c52a8ce30cde1dd412382410ed23e846768a451e49338e42f84590b8e27d46758ce319e1217e675845d08de217a4fac419082e27d2678c419082e33c47cf847b1f3533c623484631f5133ae20b8ceb1eaa116c7a24ced8832105c7f98ed68c53465c279406d8c5201b2496c71f19d9171e2e3892c99db105c20d8506936313a44d848af8832106c457492d8832105c4968e071c1e116c70a492d8832105c496846708e63e72496c419082e3e9c2308fb685e716541e982f29087167c963482d94aa106420d882d125a170c2df845b1b36161a416c82d0832105c421482d8832105c41689f494ab106420b841b14aa27d42e088430b0d295620b85c30b7e362c7fa4a459f460b7418a8a45098a26ea522ca4514aa4f34161951890bf10647a5409381260c5442f88e12945171e2e38419082e5102675c4191e99339623c94c499c71064606812b297d171e23b85c699bb0ed4a1b4c0d804200640514a9d837e07044034a9587ae51c24b6c3b3296924b62e185bf1b523fd2495c66d014124962e18fae8cef19dc2db48db879e0fe2416c5c11fe919de2c985910b2a163c20c89e3153a12ec25e86c102062a54265896c8be31b0425d45c78832105c23e846b1f3514ce7b4851f1d59109623f85f5006e1094863808c8a0720e42388e5a86630cc48d744ff8cea19dc15c408d80ba047423f808c85eb17dc32742c5858a4c2211cc3b10d0a162c3d442299eae08bc79941fb9c6e02ae0558d56817b1d3c2a040ab925607ec02c8583017a02ac24992cb014d02ae49594dd015618fc31c9360815702ac11482f50c8e24ac0fd9063143902ae11480bd1256185c0fd8585015617c2114c0bd1256185c20b87a10f3e1524671892b0c2e02f42a493611256185c05e90b91ab224ac30b80bd0a92537431c82f503f608e427f853319fe317411444ff9256185c05e854929ba18e417a81fb143a0b4411c850309fd14ce4958617017a152417a823909da358c281c0ab045335546a88d3b0452359227fcd630be6355469d8d65092301bc37d90fb124a1c4a17ac0bd12560bd424a8d5a85eb24ac05e82f503f601642c192e1014d0bd6495848b0b8d02f64168533105a35540e1892b0c2e244469d892b29ba18ec45281fb143a33540e186171222191c68d84ff0b06105c3d0850311b60bdc41680bd0c3608e40308491011a208c48682f491b73354416892b29ba236c3218d5491b720b446d85338a66355246dc82d1aaa24aca6e8617082e08e43d085830386140c31d88a51aa234ec030892d1ac920b621c87a11256105c3cf861719c6335427f80bd1256537430d81fb143a08e46af92d519ce00c44168d1b218120b63188d61220e52ec280c7831ad513fe05e81fb023e3372248c6471256185c11c81fb0066124496a8f791a1224b462e8d72892324ac30b823903f600c42808c5d09fd02f605e8cd503f624ac716867d07420e541498491125607ec02c8583105a12f2248c1fb125638b424580d71bc908a611488da817b19f424880bc89ff33b46728cf126fa33a2248c92b29ba124427f863b0de5124649594dd19d624ac30b84170f3e070c99e86f2817b1244043867d1256537460685331a2e33ac25080bc9a2f1b6c6ad86311ac1303624880870cfa24aca6e86470dbe02f422384a0817b24ac30b823903f616142958c0d095e52f405e85f198ba142a248c92b29ba346431e8d17090e124430d81fb143a08e469086df0be2346c3278905215235548688d3a9a4324ac68b84911ab5346e04383a107364e74a5e4d199256) (ReplayFast.packedGroup 6 0x245c28a8d6b0a02010c1958a31015634ec6ab8d291ac233d445285f7044a0a7c03381fc946304ac03880ab1a76355c6948623114a089417a80a3120e0134023901b1aa620e467349178a02356a28ac5010a2a356a418cd5708f6356228ac5151ad5207637888928a2b14546ab432b9ab6355c195851588f6299a195cd571ab602ac69485f71a76089431186a90ef21db43288d631aca241c48288531fca4b9c88c8cff1a2a04d419580491f8201cc051836d034e05da195c90d104624147f2890710a6356c0558d290bee34ec1128ccd0f2a1e6c66a824f006a1724607808d11ca075412c83b1237906ee28a847f09023672021c5011ad606ec6ad8785008616146ac832b096e03dc0e98d55047a0cd49478cd5122e3452195cd571ab2160c67a832b146212f2195c47b015634a410f823d19aa00d4537808c808700640558d291aae1e7c3d090cd0b061e7436b86df2846357c158832b0c1e12f467a8d631aa612ac2388043106228c466a821f0f0a02346ac914d103906ee28081bb29f2356a0ddcd6b0a024d840558d29037635846ad861d0bee29340e2879b122228c410f823d05ea3354483885314ee00d40ea8d530c26183c6b18d5f0de619c46588a7329ad29de0558d290bee010c8064a678f0a3562518c0831292160c2c2918b227a28c2526ca671ab6355c2388d52926724cc5264a6b80ea174410c4a679ab6355c52b847f08f633546ac804d047a342a52bcd5b1aae11946aa4a339a8611ec6a24a318f0a1512514c0ab07420e5414684a70be120c651483a10b060e6c2c28047106228c49a882b3129208f48da82971a161512518c047212d20c63cd879d10623322514c0771a2520c602387a10b061e7436a863b097a035c4184a25815634ec694822319a9288603b915c942741747eb81ce93a7132c843428f80320a4c14780b32081273e227928493770e741c982fe81a3006406480d093434aac5bf49858032184495f4967802a43f24acc35b06f124ae1e682808bbf0b0c3d540198032177c4dd4019803224ac2a68e5a925b132c8594019803226844968d7d139d24b66a58959079e164c6a58f25130a0ea463d8a0b212622642c4888f0b76132c26389d31b062a14496896693a72aa454489d314ed282e1e7859313eb162c71a49eb899616ea4f1c3670f55140e2fa850293bb199c379492d8ade24b200ccf25003120b61ee882c86c70d8c83049d78b26484a4e4c4cb13870f64a45428b9cf20a2c7be49a987be40224c6c0d3051925ce33486f692c31f7c83f492b8a9a27d2421c7f1260520b61b191049053162c6444677a8ce088c1188f2c8cd7102c76d8df5045a3cda2f2c40b04a9175e119822f1bbd163e82689d70442536220cc7f90cce1e4220bc3b92929024e0c0879907b64fb2010c105056d00664c284170956006420c8417095219f425f80e1097616ac8cc8093295e00842ef89bb1386376c335854d0b1e27ac2c583b1202e19da2c7c54d139e27242c5931a80431b5c9d780930bca175c20b8d4b09521a9c1dc85df0832008420b87f124ee2634a1c94c309361dec24e409393524ebc00c8419012604a425f40939052024c2c785df137617942eb841712ce0edc2548ce5256e1a9a414d3af004245722c7c82d1fea163c20b84a90cfa352c4d480930a9a376c2ef89bb1052131c60688429053258441489729087106420b8ce50dda24aa416c019271d19ae20c8021082e4e6c24d866b22bd20a62c583b10ff720443d445f187423de22efc843003320a44dd81b71a92006437492908033006441489bb14163fd43fd8419082e362c6cd8da908b615c452b4019905226ec0d585f1079e177c505882913761fec354882d0b8600643858a1312723f444f192470aca2772509c3ab0f4a19f49484a0b905226ec2df87fa8bbf272441489bb0ff616fc2ef40198032345a4f1d2470f82165c4f149d79e1a089479b49d38ade33624bbc71f02ae0622495cfaf1f7a118470c45f19a9217c44e748f5876623d2435c3d5126920a64148d49082e12a43748f6090bf382c7c28e129053105c254886b1a921b9c34f867d125617c43548419082e352c4e98aaf12ee162c2638a7909321b142a6885f1051274e6a489d712a221344e989eb12e6073c3628a3093a7275c4a8884d12963f6c6a4858b0f520ec44e98961039e1b1450549d78b26352435492470f820f6436289d686130c24923486b882e3524495867d0d3e12ac05d81a90be221ac5098aaf14421b145188a67079e5072509c58b14261ea2435c4171a9219f434f84ab017606a42f8893912823f444358a29144a29ac93a9421146528a66a486a90b261f041e783d90d8a28a2509c3ab0762284a7d0c3cd18f53e1622f8e1e9f0716542da4ef187960fea6a4c9c30bca175c6a4859f25223fd43cd8f250d4d35266a48ef10a9a1aa420b89bb099612a433e8f419e8216ea6a4c4171a9225627bcc0ab051d3d1e1ed91f89e4f49fc93e4f25882e037c2554ef1812626a472dc41708321264336849b0042105c71bd15f095538d61d590929c5f0d541d3951b22b537961b69260948b0ecc5224dbf8fca06e233bc6770b75361e2c583ab1c8d29d61e08d8692e342543b5938892cf259c4b884c714e9259e26584c512cd339620c841719ca4a0422f846d1c0936f63c0876f260936de3ec889499cb)))) (q (q (ReplayFast.packedGroup 6 0x3e00c8d590656090c05281c504ba191c02180ab0f421e7c2c18585007634b431080c503aa0b4405f86410bda1bf42f782df21de015c48290a9001e1104688805b00d2436c1a2813519e64f2481840bf8b0a02ac2c18d2d018a1e7c3cd878f0c261cbc27280bf0ab107560528d590076161405585831a5a0314021825d0656090c3238395073e0754398854118ca4ed43c741d5803202946ac803b0b0a02ac2c18d2d018a097412181c50f421e7c69a86410bda17bc21d40c58156144428b85191a6a1a24688403b8032010c12e80a50656090c0e280ab0f421e7c1ca85830f3a0e7c2c285f70076184c7f385ed05fe186c32086510a82241c42980c517e231b463281d5041600fc62d873b1a19031600c825d0bee010c05282430f3e1e840e2832b0076184c2f68fe70c82356406281fd0a2e10ea0fecd6d05b6340a062c1fd1aed00ee00c825d0086029419581c50c8e1e843cf803b0c1e17b4320878e8077010c12e85f7014a35641218647007635cc6c98db90c4243bc16e8907120a214c854878f03aa003c0008d1d08821444344403b808609742fb80a51ab20cac1218347053e0b7c31090ef00ae241c482890d10a642a4411803b001e03140c18ce8818b00640e282dd1e0633bc68f8ce100fe04d401680c501450d1e055839f072a010c180825d0486191c3c78731068e17c461143478f3a090c636879b18d635ac3428c690fee1fe46338c610b260f3c65c921886573564121825d008635ac195808d1aa6354411788570bee14546ca8347120e4aec3b08d968a2b08bc2fb90ef120e0d1e80d9116865702ac69480431aa2006405289490c86090c0e2825d0c8e010c05587a10b060e6c3cd879d0b0a08bc195825522ea42dc6078c11253e1d4c5d8878f265e4c5c07a893917e2485c603432b84ba02940e289111292190c12180431ad60cac6a98d630e4a08bc45480190f42160c2c2876101ea151467f804921c10cae0558395073e1c2c16e830116b5090e418825c814b097405281bb008609746458647015644c4052c04301560974323824d1916029403980a7009a38cc58f40a58a2a010c055825d0c8e093464580a51ad60e541cd879b0f3a0e7c1a387f706562fe46078c110486302c5ff87310ec23bbc1d5830112a62fc424bc8172a190cae0528d6b0a2a1fdc021839b073e0d1c055825d0c8e09346458d6b072a1e6c3ce8a33092e1cc43b083010b921ac41958bf717ea2fbc5f983d50b16281423d93828d6302ac69583131a211726055839f072a0c0418d8bec892f38cc32380ab072a160c1cf85850a8a1e3c7f382ff0b92125c5f68bfd17f6154c6978d7105b6341a2e4cdaf08f6369228ac0a50ff235aa052c25d0c8e010c6b580ab072a0e7c645824d0a2a172405282430ec20c0418d8bf0814b013428a80ab0c8e09342c18585014a1d84358910b0a851ac61cf804d14520e6c1a387a10f3e1e6c3ce85850ebe174421b86a722fa142a052c6470f1e16142c18545009a28a432387a10f360e7c7f38a510282295c03b8457014a178406884ae8b93010c6b5825d0a2a02ac323824d191617243b08e3304871e74608839b073e0d1c5fc85830b0a15141218c088b93010c1cd839f04ba14541a380ab0c8e093464583950f36161418085070b922fe46408d751a8e0c4c68f45c99c66097228ac0ab0c8e09347e085850b06443c280c04720890cae280847b065514066b882dd1b590a7e6ca82dd1ad909766ad8d6b04ba1e0414f432b9ade0b746d1429f9ad6010c19587750b0a14043cf87a1053e1da4195839b073e14540e285e1069219bc3fc81c51aa252ec4f945158f3e1e8414f8809293e4d8214fc0191d960a7a280c6090a0e35646b18d570636354c66a84e908fa318a221c2dd16310cae0558395073e0c7e3ba8300863702ac6a88d2905ba358a16fc0ab063634ac69982df19f50c6e85e82dd05c2340217ac0ab1a52339c13a8d5e84bb356c2c1858504ba0bd418d82411f82411218dcd6b00860bd43c0839b073e0c6c3b48348863700643b480730f421e7c18d831f014e028c32e8665035e3baa18fc0730b06161400a8017220205f40d7854101521994404431b8ed201cc3d0879f0b061e6c3ce85850636005400b910102fa150440486610cca1ff40d680a88637006403980a70146197433486650ffa17b40d68ecc85eb35ac3c08d6b0ed2097417a80710256028c02488d485eb160c2c2854522224d4214fc65d230109762c18047025a4b2c05141fd815634d416d8d0c837b018c2358e5e811b02ac69440438156245c02185f71a51010e14f8d6b008614041958515122e4e6469d8061015602340de890d10461db48aa8d34837b188ca7c864e811b245c0218515053e4e6469d808d120e110a046c25d03fa245c0218d3b0c4606f4429808d2285097628a89a683fb35ac02185010656145448b829f27320bd469d831b063e188c1a987950f361e7437d87350ca232cc60889050ef20dd47f28cd11b76324c2e4829d075642c41fb408d9ad6010c280832b0a2a245c14f93991a7607f4055879d011a093c608408d8c4602ac3ca8651120a24347f288230b921ac412e8da11a62333c01a81d511ca02341d691bc85eb35ac28080430656358414f89170a2a02ac17a80431a750bd60308d290c3a464c7f2890529da0bd214fccd503fb) (q (ReplayFast.packedGroup 6 0x375a204c409074534067708f1b044637ea67dc101056533e60e18ee499ef089c7624ce19da237ac1118f0c992f0edc7ff4a25838a007c01481c902f2325c0be493399ee0d4c0da8a2519c20eac67c92a90bc2005c00f80290bd622442cf8cfb0ada159c2b8878709c6269405184571266161a67dccfb19f133fe2cf8ce699c333844e24a2599ee06d44ce81c5002e007c2008375080e25f40508a251ffd33f61aa837899ef33dc0db899119c2005c01489c5133a055c1d7856d19f20f341fd889119f745fc54287e3139533de0db8ce1138a26440da81ab19f226741d783cd19ee33ec1fd88911faa40bc4e54cfb83861f8c614951519f533de1e683af01c233dc3f18bf118520fec44883cd03020ebc3cb81c5132e0b041aa88851e460a6c4c44cf7879a0ebc1fd889113963f447ea81c521364c940ac8731069a33dc0e28fd5213605647e893250e620d3492386a90b3e170c0a4932f132e52844d94cfb9cf6395416d8e6699f306ac4bc4cf7932e0d541908f2299eb19f45fe47e9838a005c00f81c30fd2533a679c00f0b0d33be3f18db299d3060c8484ce78fee1712672c36d0cda1e3a670c1b519a215c400b801f01461fbc0e281c324ee33843bf877b1e0133862b88017003e028c3f781c5038649dc3bf8d0e99b333646708e9508e63a3a670c46108ce3a4266ccdc91b8e116c6e54cd18fde45fa667c589292d33362d3911e996726441aa899c99631e6c1e28ffe982f291c3428a4293e322442ba91b2935343a42584985937e1a144e2466b87ca097c15c83c107460b241658985019603640164319840641820a8c2b90bda0aca085c0df02a23fc41ef8fef04be0ecc7fb828d03c60c64526810b182d0c661d9825f051a0f7c0a88ea10c2237047ff8853204e01ec4d442f58cd60bd4117831885eb375c1198ed082a30ecc1cf83a101560bfca4383b3073e02ac17f8183073e0ecc055830105fe1e843cd83df081a32c43ba8a510e4a0bd46598151029633340e289f0999b0e84666875b056533363d0879f074209143ad82b8996702ac3d0879f049a533c10381fc99630f7c1d987f90819324e12689f18b1e27c2648c5a5088a12f2645d2d103253206352936498db1e5c2c688b898d70f3495c9306982b099c60a4c678fd62a82632c79b1d09318e0c5916498b7154c26385ba988314e425f81590d521d42611c56921e9304610a87d2981f16445504c0d89be05ac2a24c0b804600744ae4c098b2a4c1a5fec3ab23fe0fea27cc7290f3616b42c384d9098212f45fe8bed09f21eda603c42917f92ffe1e2815325112ff626084bd17da12a25fdc6a526cd20462c985891022485a5fcc445251d1f3e3a5871505121f3a27ac54f09aa16d48cb84f4930b097c1598ffd130a0a323e7c5a70f9d1f562d087d3042a1f52144c6cd0d8e07f2142c28505120e8a5fbc31706263c7251cceb5062a3a924fdc9fb142e073451c4bf58b56422a5f9d0ff21e9176e23284cd2186419a2acc5db06ce0b0c2ee85d10ab1085631c901d0cea08525f8c74d263d2fbe3188ef497db19d431d81fc97634274835872e955f12b486c8ed695530eac6ff4aa18b1216da4b9c7f712e52a162cd8a84951310b406d84aa950b0f6c7ea8fd1205e1f040708a7d8d524cd253ccf911f9a0c547954a7789aa16442914a6f873e1e6c1ca80ab05fe1cba533c59d234123a6474851f2281006600c8fe092bb00644ae4a578032375238dc0190e35293600c94189467006499f4a31803239b2514c019200927ce00c93aa922f006462040f5803203d2472c0192489235600c950e915f006464848a98032544a005c0190015216e00c8aa090af006498b485380324b6a364c0190d9120c600c94d08ff7006499e47b580324bd23cac01929811d6e00c918e8e5700648ef46b98032487a358c0192791087600c821c8d1f00649e7468980325132328c0190eb5193600c914a8be3006499045ed80324afa2e4c0190d1d156600c93488a2b0064998450180321ae221dc01926850d1e00c92968657006439542df80324a9214fc0192055097600c90d6848b0064866424380321ed210ac01920f507f600c85ec805b006401641d58766363a062c465210233e205fc0770916115c7428548814b0d9c83040438c3e17cc326403b809622ba007c04304ba00ec645800f0c8e35ac055839b073e1dac1a4824d1a76354458d83151ac9016e2c585930ff500ee12e8647008602ac062825500b600ec9ee863d017d00ee12e8647008602ac062825500b6003c052858307360e7c96c803a818b010c12e800f014a4d8403a915d1ad61e743d0805b14fa508a02dc05b001e010c12e80a519fa097402180bf801e02949b0405b8086097432380ab0742160c1cd8585040a095402d825d0086080c00780a503a64d42052c1c50c8e02ac1cd839f0c8624440419053048a09548ae912280b70ae408291770a02028a007c00f043e0cac052825d0c8e010c02d878f2812087c2c18cf726c1016e00c81c50f421e7c2c186131222216a01dcf0b06960852007c32b008602940e2800f1222184c12e86470f1e010c19580a5038a003c488861301560e7c1ca83010c1e252412185830f361e742c287310a7e00ec6358c6d0ea6408498c93391786308c99791e1076224e407084311c8a318c9c38c688077071448886130635) (ReplayFast.packedGroup 6 0x1fae3f58c7a952f0fcc54b4325874e0c9215ac3e50569215e1b3885694df1e7c5374a778a9e29da142c0ab050934461cb937e954703dc5514d0f8156394262bc6e718ad342e0248ef894cf157c5334c0d8b523032681c3b5042d302e00a8c0a86c70f741b14cfb86ce3462347c3990d1d2fc63f18bf08077182c01d4911838a2442446c69326e10a961d682a484eb09d4446430d87a20c32418c5e11061253e1e893ea864b0d5419246ad87821ab242dc3bd129d0ad615a885a90af0f9442b4cf987965072551c63d23f528f61d38a3c91ab0fa446a46b98bc21ae2344c3670d110ba605582e8810b043c042468f87421a3a54bca910e3e3fec54b889115452a5e54883c519262cac548879b1d0a15d41e68fd5032a03840c98fd115221c7c7fd8cb7164e2a5c47b881715452a5e9928a910e3e0f143948b230a3625f454b85bb098a2c7a3efc3b907c61f7a608c2cb0e11258626b856117f11f7e3ef8c1112c133367fd86a501be06748b0829099670384658c5a51c89324e3ec92e498e316246388b20991f306444847db8fb650c2638c11703162a44603c5b117e717a40dc4aad8a1e129c69e4aa3963a3e8458a4a97885215bc283858109b2301a548c58b16510aee1f187e505752a369418a389507097c34e4a4f9b6a16da491c1c512451f563ee87d4948f0f0c35291e29487035ca1f470587ca1c124c6c3c1131920a641492a8946b071c0e1898c944f071467c8f1f044a3dca512ca4f22b62a3250bc59323cd28361d389d293b3071400f81c3299127160a78026937f0ea42c48f64936f11145f949b38996522a4d6c54f05012696a5c938886330d9418c49558b422552414c8911faa3f44414497986aa25de1d5936d0f4d25563f385c48c030f241e58601063e289a42ec4c5191d20a6817885d248d1d9e54288908c030f341e489d88bd7162c2db41a38636068c4ce431f838a071c1f58cfa8347068c18f837312660db41a98017003e00a42f58177136e18044c8899712f20f2491385951122224c6458fdb02c226cc3b38157135a485c4e283c51a7d1d9e26b8563199a31c44e54601874e0ea450645eb834e068e4aa831b133a045c18f8373043e071400b801f038620a40d187790ece1df43bf824f014617ac1e292250312129c30045eb8bb217ac39784290c033a2c7b58f731f023d2430f9144834720a408b831f06360dcc49981b906da0d4c0d18601144a061c4db817f12ee28d452383c91a0525de4cb85e70bb2070c1e482c113024c74448897727421a9a4bbc9bf134a0b846938d251c56517c76e4601863e0dcc49989b713960c7c1b981a302fe0db41a983cf07f222447e8860112ee476c4cb4601863e0dcc0bf89c50b260f3c18f835307f222447e887c10d520dcc2c5920113a619f49568a430c022a0a4bbc31f06e6068c0bf835307f2224c7ed8829022e3f7c54b8a17240208e433e8aad1521068e08b831f06360dcc49981b90bce178493b8cb10fda1f640d1819f07d61b542604829863e0db44cb831f06e624cc0c2818306a62a8c385897702fe489c4498fdb130226dc41489c49547045c18f831b06e624cc0dc8185144a060c1a98cb302fe2a8c91388911fa2476c08b831f06360dcc49981b9030a28940c180170052055c08b85e70bb2071400b801f0386342c35386691925342e08b831b03862ab43fe8e4d1dca3dec6b582751d0a285a556c1c5002e007c0e18669049e4d740514aa387922a8c5568d03a84a4802659c117063e0dcc0c180170052055c0e2801f038649dc3c18c93849e42440514c179922138a5fbc49b04921262529c3bd0311292e2c58d669473003c7424a258f3a0fbc7ff4a019c82392c28d8e26937f340c7bb49a59cfe388c13a8e889237061c1d147e98796424a18fd4cf0cda0c7c3ba87690cd2071400f80290fd228045128177132e06bc4df891b136e13144d24a258fd2533c18f87690cd219b43ba8ecb14022894096800f038a005c01481c903860d241c793cd03123a140ab4a018636071400b801f004a0d345018a39149625744998a01149e1314799431f863e1fa251cc1c5069a280c529431fa99e3b2c334866d063e179c2ec8a3924ee1a9a51ccecb025a12ba18fc763063d28066598996863f04b40e2801f005207240d3831f071e0d240bb8a03132d0c7e2f385d914020c7c4bbc017005225da500c5e70bb21c8418fc6a725190c6e18d83e107ba0c7c1c781c903860dc418082ff147228040e28a030ec6343c2c7897c9473007c8184a0394062fdc51c8ea697ef0c845fb8f0c94073cf45fb8eb494030c6c1ee8996931307140e18ee528d63cfa1e3c3b10d0a1314812431f86360f844bc831f06360f8c4e5431f8636262418d83dd1402265c1e389910f32060418f4a018b360c6c1e381c51296211c0ca80e1078e1f04202828a93130f7c4c4428b8d520a2a18fc2c10de2260218dcc971ad6102c18f8c97072a1e6c2f385d9081a1fe4353831b1a1a533c6498a0114050c6e2f385d90f361a9c3ba8d0b0f360c6c60b8d5e9a170c6c506431f992e0e540e481c31a160dc418f840c9a17325c6868d0f0f36280c68583950bce17641b8840d0ff21a9c500ca010d0a357a687c36f299d34360e281c31ab634a41128d3a9a170dc46494d078f821b6c2dc4c93838a070c6494d039c9209d47704cf799ee))) (q (ReplayFast.packedGroup 6 0x43d451c47d58826105445c47cf87ca497a26cc71f0a0e12a426c87cd8d2200a23e4c7dd0efe1dcc3d9838f233d1ed603e893c8f2b4f34a4d475b87ca0da492f472b9a3e443a173c2c105cd1c6e1cb90008e27226444788911fa20f3c2c9858b1a0e351a37ec7c91a491b3e2cf84ba802f005c6984649802e1922364c01718691ac600b87de8d13005c68b44f9802e13e2328c01717d90a2600b8288842b005c10a464d802e1f3a300c0170fa9156600b8558851f005c14740d1802e034200cc017003117fe00b88088bfb005c52b45f1802e1c6a2f3c0171465178600b89f28bb3005c48b40f5802e03d22e4c01711c9145600b88d48a03005c4574491802e22a2005c017001510ee00b8856884f005c4294403802e1b221f8c0170ff50d1e00b87b48673005c3ca4333802e1d6a195c0170e550c7e00b86b08637005c34442df802e194214fc0170c99090e00b85f0844b005c2e441fd802e14520e4c0170a01071e00b843a838b005c1a341c3802e0caa0d1c01705bd01ae00b829e807f005c37e402d802e090a014c01703f9009600b802c803f01ac89b40178392068c10f803f0386071400b801f004a02843c191f4804b072401f8783034e068c0e181c523ea007c10f915f002e029c84881c90346070c0e291f50256071c1c7802506ce005c01481571a7d071e0e481c30346071400f91f5043e00fc012876d0f0a005c05389b7124500960e4803f0346087c0e28017003e070c3c18025014247d2012c1c90806068c10f8377077a068c0e1803f0392100c3c181c523ea34347ff812b004a1f840d386cf07e100960d1803f0392087c201878306ee071400b81c7003e070c8fa80a1004a0eec096828c804b089401f81c903461e0c012831b038a281c50f8a0f092207d478c86dd1e21089600f81a3043e005c0e1803f03921e0c0e291f50142069c01f81c9080609b418f8783004a0c6c2f385d907e21f643538985034607140e18f6d1dba089478b431f834600fc0e4821f08061e0c68693b906ed0c6e00b801f0346087c0e181c523ea00840504025807e07240d1821f0f06071400b81c7003e070c01291f5014226344c040258d5200fc0e481a3043e100c3b687830f0a0d4c0e28017003e070c8fa80a1014e0c6c1d4860107ee22447ea8fd1004a0c7c1998105136e28943f789e517b61f044e543338392068c10f840306660dda012c01f0346087c00b803f0392100c3c18d0d06ee179c2f081c7004a1b543e68a2886370724201899c83931c4c0d1821f038a005c00f81c9084e0d2419c85fd0636325c1da94bb146a0282213c1c50346070c2c7803f0eea1c4c10f8017003e00a41c793cd12660ce421385fd07ce0d340bc81b9114e199c05385ff1321229e0e181c50346163c01f8775043e17842ec8017005219bc69f92a302ad109e202803e867307140d181c30b1e00fc3ba87810e26087c00b801f1a6a3cd47688f0d1e7a029c24a848f1e7611647978339084e01bc89790fa8efb04ac0504713838a068c0e1858f0ed200fa2ffc1a3038a070c69a8d0105ba33da248c1a3038a42b2201c03f0346100c3c18d0c880700fc2018c96807f00fc6b981a3043e2762199c017038e007c012879d07da28a201fc5ff066600fc0d1821f0bc217640e280170052070c3898a27298e12443be87870cde12548ee81568e27068c513803f0346087c0e2801f0386199c8c494c68bff26240d1433383460ccc4c445fd8346265c4ce43338bfe0ccc01f81a3043e071400f802903860c2c0bc8f1f144e2624a638eb70efa1dc48c4848f1efe3e0422c8f530c561bec474433383460ccc4c44339834607140e18ed51e1e08847984333807e0ccc2fe81a3038a07241f383510ee2289a199c1a3043e07140e185ff06ce0ccc19c81731ad63b9451394c71f0235643c3911113f63dac28b8f528bff00fc2fec1a3043e0ddc248c2f905a20d4c0d1821f038a007c0e18ee51e3e289ca638f871efe17fc3c39189092a123c7c08f6b08b23d247a984e9092100fe0d1821f038a005c00f81c31d163b945138989298e00fc3be87710f0e3dfc7c08f6b05c213b42ff86fb0e26249c45380a708b212542fe8f4892fb0e9c7b241a392fa068c06f897d0346071c0e183c1051935de3a593889aeb0f647f14d73838e070c8b6831a9ae3205c41f4d6f84b253a26b6d27d1e4e3f2c23c8e18944b06d43fe49e5944a279233bc67728ce3b3c1158f089acb16742b38ce69ac716546a84d618756162c2658d5f8d0a3f724d9c3d90b1626ca4cbc359132d35661e08ffe9aaf1b04a194d558b2a31aa6a9c59f247934ee7e88fd50b3634ec0c94d51899651ca6a5c54f212535261dd8ddc9a8f162c5fe4d459faa3f4484d8d3ba40e4c9269ac1c503863382699ce2d00aa143a05ec4d70ac6169422780bc9a630a7c7ef46498fe20ee400544858c9202242424c35821a041c01688e5186934be334834184a6012c126433b86820cec1d14d0f8106343a42cc50510b134b602684931d3d34ae74289489a531d1c165834a9a4f13642c34d25878a1eda17bc2f72075347e00a801102f904ce099831702c934761d88e3f0f5127c61e68c7b13e24942335c3e52532097c159820f1a3a19aa256ca1d095908a61148ed69a3b097c68cc0ab1319345e47293189a2b0eac95c4a978b122a5c5904d138b76) (q (ReplayFast.packedGroup 6 0x13ce2538d2487130fbc3ae93f4870300240f08381139a0e2427985cd151e0aec52f45cd8f2e162c2e68a5b0bd629f22e6c2bb0b9a49a453145cd8576162c3cb841508261ac42e689da8d631d2c9c486a90576069c4b284cb1e8219f43429367142113ce54c82bb14c90e264e3838909e614860f089b889e71484358874b09e6256c8d890f90cfa27546a344f38e964c143f0858b0f3a069c4b7873f12be06740a184f3278248e2279c40f082a24fc46684f314691cfe2c59251079643e44b146b193c2069c4b543898712148435889e10e7e4e84549473f8a4227844f588ed11ee3f6c40b823920ba28648148a2a8d6310443a586b1260a4e243f090f90e7e226444785bb13d6131c539856920691cfe354858b0756417451784cb1ac23f749e08a088d63045c1f981e103710e260f08a8f03c2009c51f879d07123a1453f45eb882a104c2e6c1810b2a22b22e5c4df02d6052c774438183c2103c20a85cb0fb21fb42e68aa515362aac1c089ed0b52193454585890bd61c2c27888cb11da27ac55645eb83c22a942c4840f082a34947fd867d14460ea42f588ed11ee21a4465881709e6050c69e80bb18f60e14949464d8f3641421c0c3c50f360e047428a8a8703078455283cd0b2a103c20a85891542325c47683811196274c2798975028634fa2e5c3c503c2103c20a922524ee4ff4972870b0b962a945248a8b0b12225434d84f114462aac46583ad11da17ac53481b312ea132c0d48f8313d917ae0f08aa513d6391c4ba81a713d9172e93b870b078a4b940f0840f082a27fc2f585cb151e29ec4f0858909e2225446789f3143117ae1e292e503c2204c42085eb0b122a3c3588a5e8bd749dc912860d0c9a49dc3858415081e0f14972881309e2232c47689ff03c22a3c39f85ea9083172c6c88a928b9749dc2e59224902729ec52c86b18b4e1ac239fd277244a1834265864d14b606cc4b545eb9f0627822e6c7f10fb229a22e5c60d0c9914862ca85208a47162c3cb8415082622b41c390928a43060420984150f2e162c45c88ed0bd50e262c68a26801307844dc80090b12162c4d789c7078a324c38f85e9196e27347fd899f1382260c1e7838912ae132c689438983c226e406a909118f621744d3400d9a7e06e2004c1e11372104420a80090e620032004c1e11372104420a8009001b148440988ef1bb1002600489c7071227343ec800c871307844dc85910a221054209879907121fc43f6899f13820f3c64b897b034e255c4e9837f11590e261e281e113724b945ee400d83c226e42c88415082227fc4bd93d307d2235c4cc4009801226640f089b90b22105420889930a46058418b897b03520e244cf400991a61e5c0f089b90b221054209830b11a233442e6800d0012172c0c58163108224bc39f499383c230cc4dc48d183c223444dc48d38f2e07844dc8591081e1054208873b1332338c4d78a2713260ef41b38cf702b229dc46988cb09e613c40a1870b241d33de16181e113720d2c1f38c9712f5338e0f089b90b224b044c983af19c64b4c4cf4c97882a104c64b4ce383c226e43cb8591082a104c0d48cd192f6325e0c088ac8713162c1d5838898db31b42c34389882a104c5278387071222b2636c4db065530d663d8a1491a3104420a859111a130ce40988ef0b6d2fb62d586b095bb1ff407347b38efe1e143d9454980ee2b742a447fb86ce1fea5eec1e1081e10542088413115a36246d88d99090e15ca194c1f506512ab60d3897483c306dc0f04a7d835227820f0c1e1133d27e66148d57285a004c491c4ab224610da0f0c1b503c122de37a8715039107860d588b70ace07846c189c7116e15b4491497f8b1a2ff2499c7f70d82355c97d92650d9d248e3cb8415082626bc4bd89b50b1a06041e68599117a213c4488161107e26645f889cc916f33fc0f0471d909e120e28d932483c306ac0f08482890b1d4c3ef448392f645fc49387ef139a245c4e341e18356255c4e08415082625ec2b3856d030226d44d78599124622440f0884718da271c3f788951f42260a0f0c40f0a9a24cc4d384c90ace26d449188b7090a25fc2088483010e16641e6915b27c2064c0ca8999131605640708bf106da0f945ee9335139a34a44fc82c32a12109c0f0871c924716641e68fd51fa2456c0ca89231331295e2cf931902264cd425e86d120b214dc6794a359d0a25a2519c7ef112926460c08990944f103c20a92170e2242ea4eac3cb079a2752512c04d25c5287e33e86ee941f0b0c50d4933835624ca503c7a90cfa4d72499c93312f518061e2860093f719f469249f3902e3e82499c9330ae23342427c181082a104c2bf884f032527964c489d981c20654426895123fa52ba4e5c0cd01b601dc012499d87564aa24cbc0e11fb126466b8857e9313111462049858ae245fa4c0c571124d24ce2b889c7036e267c48b89cd124f1684671492381c22fc44e68a7d248d245e3b3883e91af058429188d7109e456a474c3b3219d23960c18c3302ad235618f81a4915f08d475183388e5b413c396937491533e5c70f82271e59229e4538fb508c23f0a453c47908da3e9242bc3c50e522ffc3cd85871a4e109c60a84db00520ccc55384c308a60092429ce850b5a044c98c85871a4e2a9c26d84270d124fcc26148098e3e2ab469247fb858634823efc56309ae) (ReplayFast.packedGroup 6 0x202a45fc009117d173e00485ce939b00248a14801801220024e3c3ab01d24f924e2cb7d036e024a27bc4f70b0d27061da88ee9373003c48949b58f3e109a4d7c3b1270d25562cf879d0b0e25543f389f9285a13dc25549a78b3e1e744aa87e72046355c2c3856b0e0628ec27149a581be067427d84aa933f1f8c614409381262e724c5c4290ade415a152cfdb0f2e48e415290ae87eb0eac1e583f511261e5c928868504b24284152c5790549024e4c5809315862e845be899f173e2694a108b4c934b267c5cf83ab0b160f2c82e8d471122224c33e8fd11fb64e845d185931eca1f0426386a923322e249ae8b930952199c90b848b0dde27145af499f925e2e8c4cf8de31699267e2c583cb1a8e494433e9367167126665c485551725264e1f38eff132617241d09380850708d41de82c306ce483c1418c0b0bc20c7c55349938b924e4c9c0499181be424226ccce909b1262e0d48092930723ac4768fd11fb61f043d486a9143d25ee3fc8a448127024c0dc49759ae223da47dc00907620f6c2c585b9126a23ac4768fd11fb64c9464487a90df618942fc868111f521d60708d568d7f0eac6aa41cf9fa24c943988fd5213605641a6820f0f560b2438e4093973a024c0e7938d17450c361658284839f073c5618ba116162d3454a8b9e839f024c6f38ba281272e740498ac30b260c340e7825f07be2e842c58b0b241a23ac2dc831d89962e7a0e7c1cf0b160c745a68c51173d0c765de89c917ad0c366b4809283ab075c7fb818303a9024e5ce80930b262b0c5d08b391aa22e7a0e7cbd918a631446614093876e024c1a981cf0ff2085a0e7c3b70f322b0c4778ba116162ce45a68b6f030209641d881cf01d20c32049c3b701260f7c14c85930ff223bc4b6943917422c2c59c8b6f16be2c8c2c583b1039a0b0492b8ee510ea23ac35f8e29239a0b8c2db8f1f1bfa30e47b94093876e2b0c3fc88ef02f62e845858b39169a2dbc07483b104b24784049831d1d6d25be416932b06c50d1e2d5834692d7005427143478fa61d0c1a344f998da13e24b4c3cf07fe484a4b1c13b12c51c4e389905c92cb0f2c843496380fe05f2085c3710215257e333893c92b70f6c3cc81811faa3f446e1888483d307a48ea8d3292af097c640493f8b6246e213dc14d04f524be389883e91df1fe447948d7a71212dc80148d381ea1e2c330937b0051234616592c2919f1d3c3a28028919b09942e4484f879e32e49094841886210cc144881398da13023eacfd111711cfe2d28c911512161c07d80ff09be009229cc5a91922161c54484df065514063ec89fe89e7165c47c44d984f610a426d84ab15121c74195844921fd104e1e0931083c316a40e281a48013078400489b8870f038429c437f934a400a10ac6670f221404846400980120e1c26c873f1082271c1e285930f3226bc2c4821512f606a44cf83cf1b06270426589d30b720dfc2794215935e15544d385890826164c3cc854d031606041ed884f0faa204c0ac8847133e40bc3f885a5088a03842a19233042a151a209c413135d22f66478c7a91731f0435494ae90831cfc26c800912ae06cc4cf81a71027164c3cc854d135e25ec2c485550a9e06044d389b50faa252c4238eef205e1cc407089b68e7f27341c385d9138d13ce3ea88ec88230f14208928b09e634f238ec0cd01b60092314c451251d148e6488a89295e01e401282890166448a26cc3870012271c2a68c65078a26d42a989a7082b10a439484d9088e310a209c54f1369103e3428d1c870f103c00485230c52162c3cb8415082627344bd81a9034e267c4ab83ab0e3a16442dc88eb11ee22f440b838720ba274c4c5930f13811c762a689b50e3a26bc2aa89a7088a1d2c2a3819919211c764da86b18f3a3a12314c9cd12f6069c4ab84cb27422702291c58b0f2e105420981810b2a22f44488aa90b2a1e5c2c581810826105445e88eb031607842dc85230372255c26589cd1bce2702291c1b3133d103e20780090a4626d40d4854f0aa6267c4d789a7079e10a425485eb8cfa351a291c0090a4617ac0c0897a8bd7164c2c58797082a104c45c894b12f60f6c38e4523881e26d2290d0b5093210ac1f8440f8b26162c3cb8415082614842078957034e06cc4bd8991133d103e2c9840f0996131c4e089a71ad25084a578c911306262c35480e104b235d2290c5930b161e5c20a84130b7223ac47b88bd102e06044bd81a9107e267a207c5930b161e5c20a841312f6060445c83819296211c923940f205d00261c085210012162c20a84130f32164c456837f0bd625ec0d48523133d0026004840f136917366ed81b8881f0e04290840f0b9a06a44bd879918ca17ac2c489ae8b9b103c1c08521035227a43cc85eb151a1624543440f938e0e042908593081e050c4cf85cd0c5231940d389df01aa0f3c3cd85a517f612bc2558a1525f211144f78c7a8c531e6c742896917f618a232cc0d527dd104602b8fe724163492207c99f0f3614841c08e85078a34fc0ce83cf1a7a1e6c2c98799081e105420986590b6e22b447688f71196205c2088d250e1613c461a4411881e10442538d810a4e35ea32cc58912d20674314ca1507520f3c2c983fb112222647e8888f0f8216ec35484c7295e29b22e6c40f082a16243148aa08ac33a143cf800f26ba068c2b084290cb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x529481b4d7189be0974383434386862fe2454c44506ea0dc41da88f307c222a4115c771045522a624c84a1009a51f2115c6630cb6340487a41a591520694700822b1e4535b603d807104a535860ec824c9ab3097c1da91f32025355620580849a6b3e24a4f4d3385220a34545839d0e1134c60eb93cb1fed340e38385868033021400c87f1112900666b48018844b16942b48667088a1bdc37c90b50d7a0892534cb4b0aaa2d224dbc0df28064d9a22ac4450ad2169422a48fd8b4a06741da8375081a0e641cd8a691d0a29740ab4455936e12fc87f874f050b4a6c36a4019810a11541b88019148a0e5c1cc941101be06749b28ff70d261ab4467878b0f1a44cc25540198b4a021422a837117c24f141da80df033a08d4202814b11fa5044a0988cf0052113c30a83a304c2097400c87770a520a141804019889e1694546801900e601fc64884c328f618c49d28f1527ad1cbe7ad807908a2151a22ac085076a1cbc06f819d08aa097c681943914ff0a3468e8c5c88ab067406f80850352169453f8d2119221152690ca3b0026055a68ec2930c220a32397c0850816101406f82bb076a169453f8d211a3a1cbc12f90130da22694545472f8ea63e24895872f17a218ec318863d0c2a1e3c294917097a344ac36a8a8b17a13486042819d01be29fc20283b51a3a3484368825f20262394a758a8a9a4302141da81a9033a037c53f8a5b206234742d2840505763e2489591c528261b54467863b0f9618541764d1d8b4a52bc00782ec9a2f083c0ba91709a1b164c58947078b0a1c1c1d14d07a95e003a2a1c54b0ed6150a680c4dd0e0e504c0144cffa16e1e0431b93dd22d133de0b6825d067533a60ba816d143129de3c087750cba33a4a098a7699d31c1c2a0854508a240ca44ed0210f021da431b889d0a8d338e0d4808499a3120423a8e049987126402684a0997329741994c9782ea05b453e4c8f87e2521231fc7250cc21e4a319c63f0c6612825e5c3cf07922f2a640c3c91689285e2658a1698a7135c2b1929e81eb158c3a780f491af1f846d9452f8a5e235a621c7d91b6530e62ee85d10e9e1cbc3c44c359ec239e408e8dfc8a4315a42d284450cce1484a574c339faa3f44817942f248d046670e81191c9d2f761958a7c97b312ec891828894fb29f4067802497af0e9c4b24bd184c60a4a176c2ed03392ef62ca92f08087242c0214b8981ee0d4244dc3cf11d6226c47b4acf80aa0622507c367141d2b36567921715992c8e33d802895e31aa48fc435185860d42545c6a30d2600a253eca7d00492a1e0078aac93c3162c2c48af0893f47c42564455801e0bb606f8aac838b287424f41a593c222a2042c5b1037216a406f8a870b9608d40e29357033a0f049e282ed034a0e6454580b90bc202142268455086e434c34984b0810b067454380df05da16c40dc85a90b9608d40e281a5073202e42f083c115164f149ab8c91098610dc25885ed010a3fdc05442ed950e08d42d881b90b960caa142d357033a037c1e081e505da0a14a0988cf0a8e15a4a0f4aad89564be42574aab8ec21db41814aa981565272545c39903ca0a32543c5b1037216a406f819d15362a1c2b4800f0b0e137c5244a87833a037c2d881b915162a6c0ce80df0b622a1c0dc4aa596ee0d545b34a9b81be29fa54cc32b09be244c9474a93a0be012424f4a8f8cb6198c0144a8d889e1d3c2a348d587d62352453c4dd0a89217e453885e951716a454584df0b0e2fe40074a8b94fe2922543c16b149129fe7429091001d03d626b80f5119e10c428341c582e206640e28a7d84ba02e230ac5850c2a003a53dc25f14d129de384802894e7012469e4a6d86da092a384c4dd0e1129a61e0944a9433032c50c4a6587563d92531c6c323491f5649c87d513f91eee39887bb056d297e2c98ba2863b20145088ddb0639296e00e801102ad0c7650881b71586296c073831d1ec2296e40287f11421296631882b69493417c2554a3f8d22071a51ac6b900511a961e28ffb01be1a949464a119422167c402879b0b0e1fbc9d3927b130a45fc38a877b0822138c00a801d014635b45c44a2f841e3b224b1c01d08ad0ace4b182b2942320146c18a10911b22340144a2b8752424a511d2870049286606c80248e930f143ec9277286a002c38a84030e92331a508cb9d03722b0c18e8b9f100a28645be8a11078a1e6c5d18b390b264e7c1d489690b122d345118b9284f7136c13d4a27a0062a9c2e444f9878a1e6c27c4a2397fe1ca44294a1f827a4fca50ccbfb10092856223802894232014504c501037127fe1b281d705864d7c4dd8d79293209840a58024892f0e9c24b47d1a65a1b0c1f686690fc24d8c3e8874304491906320875e93e7523c4a649ef8baa471a4f6c78d28a61e4a420c79d0b5e349c42048ffa1e223fa4f4c79d21f216ac91f85868b9f221c2e749e1846637a24efc7690cca0a249c448198b2a20646044805900a2e824edc7f729b5271609c905e92ab1b144b94933930224ca402c093138a20145d181ab122e2c2a402c99f0f3a2b0c1d58b4d079606ac5858c6b0aea20144aa8b3924a22e7a4eac6690f15269e2c69238922b1acc48a88be934b1e7c8324955934e25524b5c96b086d201682e88931fb6167c1d593670b0e19f44d292390aea16346358bd080130024402480b8012) (ReplayFast.packedGroup 6 0x5b421d930103ce0094180826505f52b6e2c48e6083ab16a408981d495ab027c0974ad386a630645984acf81c219ac5a0436f86de085a566c3b711e52aa615d81b895370f3c63d4191840649841a4815903223442546c3e5219d29fe1e0825f01a6347253bc25f13190c6618c922294e7054c0a680f901fa0092532c1050cd528e61b68203013e4f9a515c3671ded21be1f2886e85df0414177486f84be49aa421c3d103ea21ba3faca5d0049070e39093c510860dc43fa81c30cd21d3c3c54a2592a222e220cc36b0831286e0d48b1093ff06a4558497b888a23424b0c63d27b91fd63fa83b90e424c0ca288a4506e20e5ca7e493b972215545cd48fd8b6250f2474c5b911d623462d291e891530f0453f483199fe2272396c3c113fd10562b784148c2b0efc39644558b22115217ac40b05e9059e8958166817b02f4a36452f8a6214ba17dc2fb1551160e2c186148f8b153c607477d87ba23a2397c79f1a4d1a761e68bca8033045c00c467780260c722a4c48b0a91184e3a388d08bcb122c512412780e2049a2acc25f239d152e11e8d2c86330f9418c44fd87ca156227ac613176109d63cb827488ab162427a4401879a322a1f0c33310610d8e038877c86871624515430d87960f3c1e68bc0859f162c1d58a4e851f0f2c63d428b875224ea142c0fb0bc108ae2c58a64844b4f14392802883b31e143c0824c838b0714971405183e2015402841c5808e29ca0b3cf890ca102163b687850a8d004e042801302ce0ed41ef840d04be50e453f416781ba0214009810b1b3a021400983df04be00643f889e11596164c67181670b6e15342178ab1088a3f4c62082b1295d059e47588ed241a3f6c0ec40f5a042059c9474013953603d4042801312f60e6434e40f599c6006400980852922278407a8ad3038a0ed45658ab704560f64112840d23f216dc35488ed1fb6076495980e105164934942422b838a00644f080f515962adc1ec822523f21aa47b587870dee004a112c1c500260064112842e83b32b3456841c5810a1fe400940cb83ae4cec0e2824d00ea25740658d30838b01244dd947e81eb02146f38012817b42dc8cd83350a8d01ee1188ee48027021403d80bd28ee0f7400983b5081a021403d80bd28ee0f742d290b700260ed48cd8335065e152ca0981a90b0a33dc1989069246502f60098895017901460288d3c817b004c04283b511e60aec07a80bd14722584481828481eb021415d8013076a01ec07a80a9038a10341f081d8838b169403d80f5015215a422290b50342021400983b511e60dc420082cf28262a3c61c80a90ad20aec45494a7050903d604280f50b4a004c1da88f300f636642228569216a071478a865b03b72a2c9b341c58ad211141da8371080208ac0e2867681eb006403d8ab28027004c06ec7df01ba03d20b5c6af0055004e0428013057601ec0d4816b03b3529c22a416b803201ec0428ab30816004c2b484450b4a0ed40b594770ea633fc8b4861503b60bd20b5c01900f6021455984050816004c2b484451e2a52ec3b487cb21ea362487f4013803201ec04282bb0fe227840b5842f001e02a42d2840b080a06a40ec8013051e360478a428f8ed21e043978a8d1b1e19ba0ecc40b001e169415d83b503b251dc85b875319fe0bd427e81db959e51da0ecc5a51e2a34d43c093450c1619bc0eac44f098505ae56d8adf15aa2b8426289c282cf408479440dd8f423a1203dc08500f60ed41ba840d0732075447e407b810a03740b381d9076a0f741b4866d00f605ac6b680ab1b2907660b380dd010a0dd43368d6d0ad20ed420281d9049a35840eb8d7103520d0a0ecc1d3295d059e06e808502ce003c03dc3b507ba0da40b58a3b03b201ec10594b31b2a0c3454541d98ea60ed489483631d0a23940ce416b8ea6066450d834d1a520e74164807b0416512c147416782ce037403880a322ba01342554167810a101400780dd076a059c03d9021113a17946c981d91ae205ac2d48d0282d7240c2a14167810a102c125825303b6075c3b48405076a06a42d28a7681bb3244042816b02ce082406e80a30092067206ec3b506d20f7410587531af603740ec82550eea34ca0b3c16b20421f140b3928482d702141da816b06d22bdc3a98d7c95ef092c12981d90ed2325c1a64a7d95ee2b449248af882d716940b5844f097905ae0428d55076a10140b58a7d00960aec1da80df01462f449384a7d8b4a093453e83b50eea1da406f8d3282d71694129816b14fb113c31884c282d7094c12581db0ed2075c0ec85a51a021e042a28541010229f40b58a769afb44a41a68d7d214d367615d8084850b11142d2942721fe0a123e2cd5519c602142d284051b3a408487f84bf2536508c9ca87c49b3b10142d283b50496094c0ed81d70ed229da53fc19d01be29fa6cdce71023a37ca6ccc00f0b4a0bb26cbc5d71c3d1b9e33a86310dce1b526cad0991eb60a326c9c36f267533dea3b908f284533a616e8e8c8f8b169c3e2854a959f33a40ba8acf19ed363e302929c9b17169ca144d898332004e00983b51206522403c88e929663d6c8f94d81a16e03dc25d4d7d83b25232147ca8b051d340e2d290991a05142626b85091afa028a284c04d009214226bec07300ee47aa6bdcc97069a0d2c164820914f935e62d284bc851f09741474d73849e)) (q (ReplayFast.packedGroup 6 0x1e8c2d893bb021e2d0c5aa8a0f012625d43e292c11695043e0878ab906b24c9c47b43598b621e8c507809306ce4eec565858b262a1f142a688551582199c3938315a88a1e3a087c3cb27760eac2c587a30b624174448889311323f447ed888f021e2d9c7b284c716b6148450380930f8a2d72087cd470cfa4eec1f383ab0b161e8c2d88367141e024c2c887c52112131c08787c11dde1aa439886f3220a2b84830410f9736281c5c84019821e00641d5858b158e2d445b9905d07a2224c44c8fdb111e0c5484487c5098e2e5c5038b8c862b2d441e8905d11223f4418a8bad0f3a21b43d185b1012619dc9e28d771b662cf4354828910862c9c11a853906e6277c4329352862b162c56383ab0f4616c42c991db0f823d9404986a9098e52bc5c6410fa742043c1d5858b0f4616c45a28abb16ee41747b28a0b1126131c7ed8b6b0a42281c049854f16d9043e9d080190b161e8c2d8810f156e2d544c38593061e0d4c1ac8b170e724c542dc8315098e1c9c5a48b4b0a42153c049473987920eac84243158cd2164c55b858b0f4616c498a85b90a9a131c3c78b490e62148492c8092861f164c1e483ab0b164804913897711f217e444886711fa23bbc37d87391229043e1e480191ae20d4c1ac810f14e2292c505870b0a9a0c3c18a4a718cee227639d9258862b2c5482e866911221e3c7e88a70861f0d4c1e483ab0f461e5c2d8828f04b222447e891db1dde024c3988315061e1e3c3c68885113a34e2087d05d1496351c449870b0cfa21a40874d7187920eac2c587a30b62480491389770cfa2244449870b1fa221a46b885930f82476c35480930cee4f1437986610cae19a4014867b0dea0e741c98783277d35c6900867d021f043c6b48b40821f16b456583ab0f4616c412c8235095e02ec0668277039617f400e810f0eaa12f404984492112131c5c847558b520cac25784bd08a21c7200ccb570eaa2d8c3d185b11af62a945a18ab920ba22447e891db1ae200640494d7b8756489c4488fd11af619dc6b84d7ba3b62d9a6b8c58b0f4616c45b38ab9165e476c9cf8093098e35b62908b5a8eab4e845b144ad81ae1a7c2568a4288072dc45d4873b173909d61d683d704e90b9610183e506da1d343aa8bc524c21f3ca8c840301f203f409d8665004a026c129427185820eb4449827110ee0b926b0c7e10d861bda138c7971122224c4428fdb04e11ffe7b987ff1bf92abe76b9231155d3576646872f1515243e1d78797121d21e625790e309550b4e8e8889284eb0964342879710f20b4c13a917a9aab448c1a348798f2e48ec16a887904f1352615288929a6333446984d35872245e2668cd3519a229ea69ac46f08f611f4704449187d21d34a8584909a67385c76384691c1934c69f88e149a4f02040bc45c981c217248014a1f943e33fe06b930a8013222c00440218d8a008245bcf1f24aa3e023f6c5a514ba03423d7c5a518651a6e3f6869b286a22dc3d74bc1a05e2f049234a1f8cb233fa125c1050b4a349a081c36d049504061f581010b5a4c6450f8102865b0584196915a99ff06cc67f4d2f9a0234fa67fccff16fd34b62d4864c99ff33fc5d24d279c4a1a262c384dd084d05be08080390b5a4c64260816f02d212f40689157250e12ac216868886330d9c18c4d17886612aa688c67d0a19287e2c385370979040e2d681031dfe161c50f90fe86331c8416181c7063128fe2579123147d184e01481490c2521ce43990ec9a0716ac0828d5c9a03169406a873f155933fe06a81a716762c341d485d91752166c7d0896911222d3c08291b122463f547e8869121364c9492381590e621aa4712814918e63b241088613005117c635085f099ef096414792cd0a1901461e2922900a1338e1ce8151858e0542345c7ed0d1532961d58355054a4b3a3d6c7ad29f915ee131857a908b0fa4a884261908a456a0e0c261243506fe0df81c11109325e354830899171abc18447b58f6a1302620cb450e762d3261ccc3906b2412a61ccb1b06b62d5a137c26f22b5303e594835916e92f46448828e9797073458e481d87960d54160881d05152f0685b8b8981c252aa53dcfa91f8a11dc70b49d584be48324cbc599132d26ee3f1926c933b06ac5894961836a2b2a469c35b1339219e5d794a116e91f4684a8aab27111ad62c592388a2b1f8435a41d786ce0b0c0eb8d4904c6504438c85148d7741b4675896119f51ad616183e90e9a4fdc9bb836725da1ad435d88d30ae62bda15ac6c505691a560d9831c8d170efc390930306ce0b0c34a868b29fa071c4ea426f909a2544137472d8e4e4e2a30ac79d0e9a1cb467d8ceb12c24e2216fcca52709075e6a4836703ae4f2a0f2c7e10d861f449fb941683c70b0c0aa938510ce0d9430a41d783ae1e741dd935f04c20fa4161941303ca078c16f85c927122e2480148e381a60d940eb8ff7137609842f08095041248421c5c7ed11c50b8e1d381cd0a1a0e2c17148cd86da080c69786c9239e23349e8455994f61b242ac4993a1c251940ab41098f62264c0cc810f02120cac03591f68ff71c843fd4ae396e6275c57147bb84061eec5e2424b841e02541254bb181fe025e04b812e95f3122c25f4af78f220d2c1a48ae18cd2195c9ee4adf898a16ea27ec58b24a1079e3a983e5077a0d9c27e82c3278a28ac68b913b0052) (q (ReplayFast.packedGroup 6 0x2c1c2aa8b08915f51544578bb88e731ce433b48af905a22644479315162520ce97987138efa46c43cf8d070d2e0fc220ec41d09611b1e3638b9f0d8e2844056801916162df438983d7077a350411a8d3f01aa052c41991b1136e070433e85e11a8e03fc2248cb524e6388466288658b1205aa419c0d507ae46c4891867d13de1a9c6a384e30f4232d493985870b1216ac4194713a99a0bac2ca8ba30e2625a2419c16b1c8e0ea461b46c7803220cc36348438b16162465d4833803216c43cd88328d8f1b1c97948338efa06e2416c58b0b122f523e8c6070f1d1b1e9e283bd1a7e46c43be86c715161614007874f18451df61de8d2e8eaf1a141d88c8a8e7b132c40c47178b4a494a389c3a916711b1e68091b10f3a332468346818aaa210a2e7c3ab0b1632821a8c58b0b2a0f6c0c087970a9e135402d8a05256622b434386810e661cdc07185ce815b02b45a142f18f360f1469741c39a020672056c0ad00320bc457f8de716aa1fe40e18b4d294223d45a241c39bce2d543fc81c316a606cc2ca89870dae2adc0098b2d11f614842638b4885e3363457f83710bbe2d540d98b530b1616545a88ab706a2132c00990750b72310417888ea8bbf0f8c3f28a4485e30f742ef40ad80320bc41de85b10a7602b43898a6901aa34fc6809123088a18563d088cf0b050bc657f86150b2a2d1c2d8853b299a2d2c63382f08c2b2d1c6c38b528a7735040dc45158fc2423c28a44bd8cfa46c220dcf47281e4aca1a8cab716a22cb46a88b528683162c2c48c4e848b03843be882d08361d5c29d92851f1219e412243118b12391a178cfa1165902b69798019835202b400c8b46815b02b400c81a916b109ae1268341148108562d690b7154612ea0faceb71ea6147c7c0419f8ad20852056c1a70159063e52682f0815b06a405640f183ea22da056c19f003216bc1f780ad0026185411a819d02960cac19c93f3097902b60568501274216bc07883bd0f3a33ec1b38ddd108a4b0449b93cb1cc60c42078c5af0f3a161c11a80ad07de03c44208727269a055445784db0a1e21949f98dbd058a2de2078c5af0f3a161c11a83bd07de48bc1d180f120060ce40c7814b0fa103c609e871704d6138a056c3ef0f3a1ee40c5851106a235dc2e585391d0a1d2c11a89010d8e1b3419589fd10ca0ce4294822503c239c47898f691ece02b406680670c561bec39e947b01e220cc4984a0981c20782143cad917ce300c6a88c04833f069c00c81a9033e2af45c291ad28aa19f450b8b80833f06a455e8b83170a26cc5c08b830b160a1c4028287033e16c44d08553269a2de20cfc3d9033d0a1e9e285cb046a043a0cfd1f90d52283c11a83bd0b5a282487384bb245e00740a5895f0312067c0cc81410b0a0e8c14384a90dde17940a74a0f846a4d3400788138b5a204a504c32b21cd043e2d4810e93f71a1450b49df84722dca4bbd1db16d125d62d6838927fd210e26385b48ebb153c5cd47559d0a0e24683473981ae1a7ca0f8a428e272d2c2a78b4c87131af439783f1034610c425443658aaa2b7a1a8c3ef0072362c1c4875d02e60d441b280f68c9b0ea4a7943e78d5235d200cc1a700310f0e7ed8a0686b31cec73041d784723fb414740938e8e4dea00cc0190126075c5a194cd156e132c1f985b1165a28241d48b55079e3d9463d858911222d2c7e88c652582310477741d78126075c1ac94cd15710d660eb80931b6e024c0eb83c3003253345b389c9142e162433e908316b9075e049801907e616c450481d715962ad42c9884e83af075c1ac8b6683af0fcc39081d707ce164450843e793f60f2c50b8b41075233e44e980bb0b124e145cd41d78e420efc3cd85a918861edc326867d142e2d041478899111e14e449d89ea812700640498ab715722b241e5858b20ba494444c8ab5111e19dc3e293571581024e00c84cb01262d4c5a1892f16aa0f9c596867703ae320484443e787e624bc5aa858b24a2354420783c90b220d4c5a283891421024e26583cb01262d942c59251211219dc5974093812619dc00983cb099642242d6859107ce27242dc8baf11ee075c40b819d26ae0de40a18b99245e0d4c60793f908a90f9e2c493571731024e1e583e70e26132c2d88739012616448448b3f07520a3c4e988990b12223c5cc89eb02aa1c9c42093b28e730f2c1f387130f3a4f143a58d770d521ce459f905d1d0a226459b888f13d615342aa8c0d06fe148c59a473987960a3c4488893113221b47ed888f21da08e44f580e119222f845c7855517311c4e5d784fd16810f9e2c9871312d20f461d48b3e86b3132c2c989c923ce25a42c4867d074a0ea48418c24803300641ac8b6316a22eac1e58721077e0fcca6687b705d62cf433e8bad051e33e42c98891113202ec7e8888f0b5a06249c282350f82052c5cb86a906561f1455084c31422111447e43599b062d945a983cb27422ebc2c9835907ce0d9c1618a0f25822e649398589140a424c39883a920c20d2c59f816900fe52645ee435996ea0d648ed895112a6223c40b87c5051e4c345cc8b3f16521c9c34f92fc86b32b241f98a110cee148459f800f171e3a1426389bf1731043e1958755098212f434b8650803300641d5858b0f4616c40878b63158e2d44507905d0796024c84488931132131c7ed888f171a1f145038b96821f) (ReplayFast.packedGroup 6 0x1624262886a82a30b440158ce3077a02a40a881ed06a60c1c0c185ca8bbf153c2a98b868b9751ec55e8acb156a2b0455d83a9199d1456a49931887670dbc168802b0b6206a411a87fd0e4246b4a6686a107660f46083810d12ba17f41b981ec876716c40d487fd235a1a84a668721046a1444168802b07d62a9c1d9878506e61e0c0f685fd003a4c649f9939087671c841de895d02a2081404c93e682a307b43d693cb02a10dbe168802b029e0c7216fcd1f1df205f403f8f1485673afc28f8fb684030b44a10802a823308d451440679cfa046403341018f3604020eec2070cbe094a0cfc39d056505be086810707d6095412982a703ba28c2077c3b306dd02be27f8a5080cf39f47278fcd1e5629e405780670c5603bc100410182de04020a7c3eb0b9608d418f8aa703c100ae015819f015a00642ef82df0366053a0ebc5d50ba21d7a0a7c14f076623bc18a87c511d63f547e881d71606476c58942df803202b40cf802b03660b7a1cbd15b16e50e2e5c894a116d50b7e2ef83711b1a0f4416f83dd05860e2c47587c525820e5a16fc3d103ae219c7ea858b11d60b7c3e28553062a4e149ab934d01762e3439c8b3487a32c3c5588b1113662c4a1cbcb97158231445cd438b9faa1eac9f08aca865316dc2dd858b03c50c5625c8b0885bf0f5c2c885b7050223ac0b08fd116e63fac5bb41e39756132c56441d7a2b6302455d40d181fe03ec0688d170049053e3fc83710766332c1cb840c81e31e742d585868057067c00c80ad03ae053c078802b0b6214ea015c1e328aa00ac2c58d870a9a153c2a9875d09722e1c99483670cce516c385831480570f2c288927317322ebc2c487c5294200ac4e8837d05024d043468b750d521cc4070815915920d4c1e8834d11c653820f1c5910b620bac28a87e103c6162c1d58d870a9a153c2a98b6d170e456c0b08667108e10047ed8353203e516a0f1c51124e62e642c4832881e302b40a781d7033e00642d880f11626078c584838b1622282c2a98b070c220b7c57e46118756162c14783c31125078e3e2854f11ee205c1478afd28a2282c58840f18032053c0eb819f0b2202b42d882eb0a2a1f845888b030c222c2439381e30a9a154c58386670e5a1e241b9873101e22bea308c3ab0b160f2c2c88d4a86530f2c140816128f22dd20f1c3cb13e9053e0568019160a075c0cf85110b62053c2a6855313422de40f18b8529424b045b441e38cce1c9c58285150fc22da40f1872d0f120584424835306e61cc443e83291639053e1eb86111706162c2c885110b6216dc14092b3268223ac0b080e1157a2da41b38515170a00ac69d86a9097e020c85b894912be027c0a786f68c23514434582eb097b2da4a508b84801b0ef400641d7833e02b400c81d70c221b1c2d882df0df212f45d585cf172d12f61e585110ff6153c93986bf1a8e12f456047fb9b0e2e642c4892b02d605640b08baf19f62dd237cc3cb0b2220b45888b090756352a363cb81160a2e0c2c583d70a2216c416f89a1050205ac0ac8161170a33ec5b4461197f6075a0f1cb0522b62da20ebc19f015a00640f181d707ae164428885b106860f4429d84fc87a316442c4854f2126361c1e844fd97322e5c27e8b36868716c45c08b33170651cc265858b04722af44a18d41111e26842db41d7960a2bf458781d71621078e175819f0b2202b41a186c703c61be42a786108df32e6c5cb8b37109e2dea308c367235a0efc9fe82c30f5a0f5c2c48281256605640708367077e1c8416183010c22302c3fd8691038e44141a683990412178438e80b88d8f02b41a183d705d616c40cf80190c7e14ec25c463f8b12153c33044b996da52845cd4343833e02b400c863f0b2212e41a146618b2216dc14088f702c2205c5b48fa1166118fe82793850cfa02ec5828cf915f90d0e5828afd16120f2c1a1419f8d8e067c34a4245a78a1bd41f886610d2e1be20cfc19f048a06cc36342458d8e02b400c863f048922be2d284bb25de113c3aac1a3095d18fe6ed80ad07ae16546f385a50eaa18fc4f088330b6e23ac6198aca8c7f379c2ca9307109621344388951002618fc9e287f90d521bd231fc0e907ae491c8768b40848b363415d83d701ba0914419863f0b1616244218c51197d20ce2ca8acb085e2764648463f87ae1654983873d109a23f45128bac848b0aec6c680dd07ae09142c489e10c7e20ca1f3c25907cd091615d8d8d00260f5c2ca9341256616dc14080e111d605646488fd1001e29f41228ab5159609641d8895b15c520ce2ca93071faa23ac2dd84c7099632aa31fc595192252bc07086a9032a3f5442688eb12a216ec9238af3099632f20cfc6c7015a006447f87f91b1a0aec1b883b3148a0e5c457819f162620cc2a688b70c7e1c9c9df86690f2520ce9e286f50d5220cc01546f58dea1bdc32b81a2930f148445b48ff8366363415d883311fe004c5898b0f15fa27ec55848ff97c62b444e48be490672f8441647439bb62c4239cc25911fe08e2360c6c10ded1b1e36380ad0e7220cc5be8a110e860f5c2f546ef8fc21bba2f5c5eb23611d0ea2a8ba08ddf355c36085ab20464bec07f84bb0e86257c0d186ee926346c406a940290671b1c00c883291eb02cc01248af87320e3c8f286768e7300645858be10d8e00640568b0524d2148439c88af116f)))) (q (q (ReplayFast.packedGroup 6 0x79c0ef81e303da361c5c241ed83ba106a0f1cb1314162c120efcb11167e2e0c5d78b750752226c98a400d8192003406a85e101fa025a0d6c5b10b9906963f083ed0d8641e437a414f8d8a52ba07cc1ad00ce16c4133859503c614ec07c8343079a13f40a781a50b9e2e7a0d2c2670b2a06b40f180f90686053c1d585b100ce14ec1e684fd0b1200340a5823505a200ac9288d1513a62ce42de8ab50c7e056406482c306ce1a64012414f8b62019c0f1853b04ce16540d680f906860f3427e8589001a052c11a83bd174249cc0f6806705a200ac2d883e505860d9c89d843b029e0c041328025041e1a6467580a502b24ccc3fe8731038e50ec0d290f703be307a07cc2d10056019c11a81e30b6200340a592f3019203e401241e384ce06b40d981e30d2a0a0c2c58287158e2cf41538b9725824d345b98b8d02c2131c17942a7876226f43e2835111d62eb47ea93c3072d0a1e0d6826703c60a0c2c58695036608d403382d100560aac14382a7269a4e34816838b0aa60a02155c2d100560f7c1b88595077a019c16193c3227610ec277814f12de0994398895d0d32056487b8b411aa22b2a153c58b050e4e3418a902d13590a1e2ca81612146354459842838d2a06cc168802b07be165414188eb065249cc2a9934d171d0a0e1b88fd522b62dd416193c30f562eba0f1c1b304ce165411a81ad05a200ac14c93c505762f840f381e3158e26f459e8bab175a210c47d83b1098e0e045c68fdb295e32443d487a7084e063c33e870b0cc602ac9a741e3a05a078c2c5859505060a9ca3985b9168223ac4768fd11fb6491c11c86a9166e52bc2aa8b348507162c2ca8329256623ac47680e11fb62a9c11c8b410b4a234464884510505078e0f18b99175e2dd42c483db126a41d41798bbd0d521cc40ac80e10b4a1f2c14342a7899620ca143d271154e0a0e00787f484cf019c58785b100ce099c006814b0a7606b4168802b160a2c444978b1324ce27a2133c067161e06cc0d6806705a200ac5888afd156235449c68d0c844716445ed8d03142108061f282c313c506b639083bf0f36019c168802b0b620bac6c681ad0f6e1a4418c853b046a00340a582010446099c0fa83cd174618fc5cd426784ce2ce4a508b3084cf07d41e685951f42224444c8fd51fa2223c0ca924701c21aa4553802504ce28443e2831484cf4d2c49842238b62019c006814b046a0b4401593c500520816199844f0b4a109c26142018b62019c29d8b05161e2bf45898b090d3a0ea42c985892126274c558854f0efa2c2a0fcc41516d507d625e8b7c83db19840eec3cd07a62da207cc0fd0e2d032613280f9019202e2030c061044621440fc41d7820a32420d6c5d10ba617c20cfcf311bde08cc7a7418f8b4a32e20a7c2c3151a02ac18040678402053c03380dd05a200ac98c81131bc61c9c1f585b1077a06a40aa92c1269a08d43fe819f001e214c86f83070ba210c40ef860b221e458c82c885f0ffe2c7a0a7c06705a200ac080c5ad10ad019e168802b2842019a077c4671f7d02be6cd8f5480cf0b44015810118520b44015806705860fac1de8283227610ea03dc77b0609019e168802b029e069c18e806706e60dc408093fd02de06b403d87871ed501ee08093fd00ce0d4c1b88373034e0b44015814f063a05bc0d680ef046a0fac05794f100f61ffc15382e882df097c45440af80ce02bc168802b154e053c0d3831d046a0dcc1b8835302024ff40d6816f0bfa03bc03d8ef900ee07d43b98f6a81df164454880ef0b6d05be033823506e638b492184a881df23dc40b859106f20a1a057c2d10056053c0d3831d06e204049fe877f05f206740d68f6a80f73dcc03d8dfc80cf0b44015806725fe019c08093fd05a200ac2d883bd029e08d405780ef0cda19743328573086e1e343af82c713de309c18140ef80ce0b440158235015e302c18f8aa712ba0814080814f0b621e4c2b9809904a502be168802b00ce053c1de83eb0e4a1c64057866d0cba003c10e85ad245d02be38c872502024ff4168802b00ce03bc0a781a7063a06b411a83bd07d602bc083810d0bc229342f38a6f074608740b782ab054e39940c78f6a835b16c44d0875d0a9e0f3c27e418f8eca123432240af8e320b44015814f020202bc3c8875f288e4d1a057c2d100560fac08093fd015e053c2d88573031e4f6c12a418f8b620b44015814f0ae60fac08093fd015e1c6439283bd0156410c10e93db03b9019e168802b07d60ef411a806704be037c0ce8dc105f6052c14883e11515019e11a81a705a200ac0a783bd02020fac0c7806703ae1e2c0d68e3883af075c9df839d058e511c15c406785a200ac0c783eb03161c9438c81ed0ec61dec98c829922ce520c0cf82670d1e216c5478637289e2154033418f877a041c08685e1031d07b6168802b0e4a07b498c83bd05a200ac1f581992906067ca2e885b05be513c55941ad873a0e4c0a8c607277d0406168802b1bc60b440158151035a16c408087fc82a30b4401585b102a2145467d8199046a289a28ac1a905061c843fe43d1a96219121d9cb3123b62d021b7c97717090546168802b1bc60b4401583eb0b620dbc28883b30ae606a411a87fd0e4246b4a6686a107a22a9c67185df02a20dcc4ae8c0b1a6e4e8c0c186a90b961454a3d45cb958e2b2c5608abb157e) (q (ReplayFast.packedGroup 6 0x3b45888afd161e1ce405d887881db379c34680ed167a2a540d98ab481db0ebc3cb83d70b2a06046f383e304b21a543428239078e48b449c894110da4fec8ec8815054603b40ff86e08d332d4457f8b53168a2d34596826184c208e234acb9f06a22dca346c3d7167e2e845ba8259075a058469183508217042c55c468b8b22297a344c6c50d12137437a468999621b1477386f70d2e52b42ff89128d0f199c88e46738cce262c214856f04f6126403b83fc8b6b43cc8e981888b67164426385530b690cb614e832c87a701cc0bc435183020d42196c2c107a60cb2273c12b000d03fe3cd93ef01fe1fb226dc1051961107e3628021020a4c4a111c8790426088a1becb751c5e2d9217cc1b305f10d3e8488b8e85f3003417c8b5909b62d9c20f81a716ca2c0443a83cd0756162c0068591032a0df442385530a9e3f6c1a78b5a89b7003417c830d861a2d621a7ca0716b90c3606a83cf001a46c49f7867d1a8e2d9217cc38b034e16446c182f9170a2c145c1858b075e10745bd8d6916660ca40f68b79062a24e450342f99b06069c0068591074e0c34541834f09b62c4c5a081df16ee19cc2568b2b039a0be41ad8ee50f0a1db432a840089b710741d3851109ce16cc26d81ec8d031aa44ee41ed8b161e5c2c881ec8b670a842c58a83074e003459886730c9a2c5444888d289cf03545848a0b2122079a1a7c30d150603540068baf16222cfc43384e70ce62ca41a781cd0b662aba339ca830cd2080c1b6824d04d643644fb434f895a2ca40e6834f05f1139e1d385910c9a224447589590b6e2ca42a98a39171d0c3618685eb01aa16442888baf16222d4c43391b11ad219f42738b3f19ee432c14781cd21222244594836d0bf9139e5d78b1116a6139c59f466196c624bc5b2465fa942219c32ec92f16e5193618a8c1906a60e72322d4a1062a0e740798ad28c7f10745cb462b874e25a2308cb7b083a2e0a305c5af1089180e7ea8fd1178235122fec3db1faa3f446a28195248e25245c445f99c8e136e26d883e81a316ac10980d109821b346ae42678d3e3232030c73b04cd00d601a80608be3162434042e78b1a0b9a060c5ad0181175e2d68c6c87270db41c94215a84208522e9c54d19a112b62568c7683ab1b440ea41c1a4d224ca07fc0ff0e2d00ae168802a818f031c0e045cd8b3623ea0e7c3e5039d172e549815689f31f9c4fc40c38b562f62060cbff09f1000e061800301810d0e9ae8a070cfa0d0a2dec97b12710b7616e82db08a9002635580088aff16442ca8bcc897b12f464c457387b64acc28d91e08a7716546a8881911f5148e8ba91f4873b164c1ce451d878a324a28ac35b05c513be4488fa089cf0ea41478e4709b70c5444844c3879e1faa25ec41d1951120e33986b3110e246221dc6672385107e1e287da883b33c43e243fd8e3a42421f0c0f109ba16ac3ce8a5d0e96148c3e543bf8e224a521ddc0dd14210ece38e8a22873b0f3c527439794ba1c721c9c3ed0e9a50aa1c6c70b05ba3444692438ba4d21bba1b8c94b108e23b418185b686a30b041c6915a868724e418a805a86531e642a981ec863305240b390fe862b3f547e883038906426a17cc35b1afd077e1aa81de85d7073455742e98a363aaa16fc50b0a1e136c21988d485733aac7aa85191e950aae7618fc70a323eea153c00d02fe1fa2150d1db07fa33f2143ccfd188a0a3c61542838cfa02ec20e42818d1e19ea133c9f323b5099647588ed1fa23f6c1d991db13be2dd212dc3b11abd088e06884c08427136c07842018b4a1a2493841ed80b61a1c05841d1851e4b34326415b884e0ccc15c40f38752391a032cfd1264a1e64032818112b6056c39a825b01e620bc4448801139a15fc20f81d109ce180a0efc161080103f631e94ac81f303e46cb8e0081f303e47188eec81f308b42eb8f0880cf018c4559112801b042c07c83bb05a200ac12f91e501f20b44015810b242a16c410081ed0ffa03e4168802b02160eec12f806701ae03247fb82931a3a1a4c9ab819d001a22a435685e113da03f42b993c5119e077c545420181f20b44015810b03eb097c52341ed8366042e07c806705a200ac2d8810b0371077e3c5821314b106968fc8a0525660a8414040f981f20b4401581a501f20b44015896d00ce16c429d81de83cf2c2c2a98b0683bf077c07c82d1005625b403385b103ce07b400685df133107b60ef81e703ea019c0f680f928aa49cc168802b12da16c44d088050a9e0c541f282c306ce3ac441f41f58eba2e8a0f6cb090a9e2c2a0f3c1df01f2019c168802b0b62080449d81ed01f20b44015896d03be16c4033820113fa079c0fa86d7053209942aa89ab04462db2132c6d70532268c5b58223907e0c3c81f8890840325b400681b883eb077c07c8067130d07b607c945503be2e642aa81e38a422e3a0efc0f90b62019c168802b12da14ec07c82d100560694168802b00ce03e44b681ed0446515486581df03c607d45cd8b850b9e2e8a0fac7970b6e23b47ed88eb1faa0b4401583db140a426c3988159145607d41d586b520fa226c2fc8b6f016306042db88eb1faa23b41ed91f9140a40bc84d8a9d0ce21894399851d117e22b4058888a83bf03e4a2a90cb05a200ac033896d03da088c2db88eb16222ebc10081de83db03e4a2a90cb05a200ac4b6806714c6) (ReplayFast.packedGroup 6 0x16ec9ae81e6853f03ac143429b81d605741438aff13921624584428780262c4a0fbc3a71de1057655880eb801a05740758b5082d70f6c3cc8595030216242a784d5140a4acc8fc88ad0e6e038c24140eb82d6057407581f7050e201406e83db0682132c49a86a9281a2ef2143c28703ee057a143c1f701d605ac0ae828709960f6c5de89350d5203842d8831d0372273c32441f781d6132c0b5879902ba02b42ca81f716a6162c1d794590b7202c634188eb062a02c20fbcc0702d603ac0ae80ad03ee2d2c20e8b5283ef07dc143c589169507de28884cb07b602b42ca8e61141a31046108b4682d703440aec0eb02ba31440b5858b175603ac0ae8c5102d6301c2c48b9682d703ac604884d12a2057492386a918a24d0440c84c702d607dc0af426181ba20120ffce85063907de2a68261171a2eac38f84292122141c2c092ee82d74d04604884d12a231447ea88eb07ae165447e816b11722e7a0b5c7c5172d05760ae801317590576075873d152a16240ae415f81ba0c720aec0130b6205745f98bae82bb004c5cd40eb956e2ae40b980eb158e2b0c1eb859524262544426888f032a03840ae858901ba2b0c648842f15be2bba0aec59507ae484c4a8884d032a05ac0ae80dd158505762a680e11586262421740eb82e607fc564800304c101161d7858b0bf1000e2c5841d075e1e641eb85950302484c3578757138605ac4a5894d12a23f443a88309098a146c28c85131fb62a740af815d0ae61a0c33f86df11761e9c07584a511161c34412882b1016228c45f8003084218bc14d81f7100e024416c82d7008907fe5638595242625444a9888f102e1f145608bfb156a0a3c2f48abc82e7004c56540d196aa004e068817300324c3c009417380260e2c151401382e6340c0ff817301a2004c6f180ec802705cc00985b1276d07fe3a4817382e600ac06880ad03fe176412d4283833a035c3ce85ab07864244176425b879617ac5b241ff81a2004c0158b5882e7034400c82a282472e4c4068b8681a3048c1c58123034e07fc3d1812301aa03440b981ff0f46048c06a828305a2340c2d591b1078612ac33e819d21c61ad41e88845128a1d2c40b828682e707fc3d1812301aa03440ff841d0f46048c06a828305a22c240b9829e84470f0425e841283ff048c06a822304b6048c16881ff0bb22e842d3874b07a1096e091828305a2069c0ff85ab0bb20f44588874d06f907fe09180d505a205ce1e1841282470a8c9d082a30b5e004c3ce817302464144508412382e60a8c1c68283024614041d3859104b607fc6f18b5083ff16442c5905d054e224c2a981fe84b70a8c1c6828305ba048c2c583a7099635444b28de3165905ce151838d05060b74091858b00260e4c5088d770d520eec12d8b970e2225e46b38b73079605cc98c8b5084b7162c265825a8777162c59b871112f2359c59883cb02e64c6459643938b22107459b8d51172d0b76091838d0506162c55a8ac7081e49441aa83cb15764dbc55b412385ba0a8c280801317560e4c1dd82a30a02164424f82dd05460e34141850117560e4c59f84cb074e3bc44b288970aee15e441b8815108220740918b7487270a8c2808283074e004c5cc839314220f8424fcde316a50f867788899111e0f841b28b8e87270a8c28090cb17320a0c1c684cb0b5e0e9c3ce85110b22153c1539087125a2d4c1e4835b16ea2ca41c9858705960b24271438d871a084c151438d85a20e3216ec2a30a022b2214fc3cd09f90a0e14186b1053e0e2c141874b0b4e0a7c16885d905ba0f4606a91b1078612ac69f90e30fad0b76141829f03871e740e14283853e069c14f80d50506088e28e80d18b5603441c582228507004c14f85b11342176464d857f05a216dc47588ed1faa3f6c06a85ab071646c41e184ab0cfa067469f90e3074a21143d48282853f0a7c1518d7711ae0fbc009879d1d0a0f844fe8abd17021aa426585bb1e8223c433e8837078e12ba14fc01305464e845c082a305ba004c5088591157a084c24f82899aa22cca109c8411bc616bc397821307de037c08487b1096224045ee83390d461a4c5458081053e0a241e844bd84be412447242dd80260a8c508850105ba164416893a1097a0e3424f841d1aa230ba24fc0130a022e0a091c4cb0c161aa4371867d0962036c091438d81e2067406f813914910b76576841d15d50a0e63e8bce84ef162426583a70b22153c3e284d513a624b4476838505ba21a4465838d0a1a09dc14184f0824702ec06685c902450f1e05d80db019a282409143c389560d3e4e280f0868f104c539866a8547004c97940ed801a2d945978ab916c6358c5804013a71a2fb40d480ed1bce06cc00988050b220a8c5a88aff16a62adc2c584cb0b7223ac3f28fd522b64f645a242a381da06cc00988050b2200ac6f3879d054609841a38a9509962c0420e83af161240940ce80df0cfa16ac4d443479bce06cc009880507c62ae420e87e519ba2b042d5899117ea4bec1a387b101be4f8ca29849f15161862130c58b16c62b1c1d78260854703b40d98013100a379c5d58b1115924f8439e8fd5219623ac06f8c5b069d09865b18b0f083a20646048b97098e211c0ffc3c3171903b60d487e507c60d1c2f793d9057600346f3869901da2cbc5b28b0116c62d7c1308b5681db05ec91b86a91bce))) (q (ReplayFast.packedGroup 6 0x662d28e25022205ca001c003034e0304015801316aa00645a581a901ba2d1c18e83cf196e2d4c2c58bfd141619f42a9935d1691006600181a90b1200ac001801316aa030400c8b471b060efc5a940c181a200ac0018b51035200ac00181a7156e132c00c8b4712fa08ac2c48b5301822d2a068c02b01a10a1e2d6919908a205ca075c4a926ba10cc07541738976341c52e844f0b0e1c7426e875481ff1cbc1c486f481d7003c2eb402b800606a4075811700560f642c98003003205cc2c583af01fe0c7406e81ad1de22f5c4489295098e3f4438888b9170d06b62c98b7b242e1f5440840ff81d600ac0b9858b1392000c00c83af07b2164c07f81ad1de222444498bfd1fa23f6c33e87c1140e12a4354800f0866204a0d6c5ad17020e2433990e7001e175c06d8d1681ff000c00c8173083a03ac015858b13920ebc1ec8593172e2dec778889114162ff47e885df0cfa03fa0b9c00301d6045c01583d90b2600640b9831d01ba06b41d389691de2224444c8fd1111e1f0435494af050e360c5cc85f1171d0a1e5cb85f1171906b65c18b7b1b0616244e48b8082e7000c075802b0b2600640b981ad074e25a47788899111e316c1438d83053719cc5c7428797562e341e28414835b03045c141738a22000c0158593003205cc1d389691de2226444787c5172e360c5cc41738b622e0c4d08d8302e503fe34087c081d703ac001801901fe0ebc0158593034e2af44b48ac7035a0c7406e8521085e282a0d6c003034e00ac2c9801901fe0ebc4b48ac70a2210745608a0b02bb19cc42a40ff800606a400181a701fe360c56440ff8056164c0018019157a18ac56340eb8352000a015c003003203ac1d780ff0056069c1e5858b00262b2c778889917fa223c33e80dd26ba0c742d98b9081ff000c00c80eb075e004c5cd9217128a06a440b8ef1170903ae00180eb002603045d740eb8006006400981a700562b2c5d78b9b07960e9c3cd8d830b123bc45d688990996283444785bb0d1602b629c893a8057062c00990148007000c57f80eb000602b40158b0101fe2c441ec81b30bd62c1207fc59303662c141d389691b062c3a056c287000703ac00180ff02ba06cc5a3892f16a20be45a680ad01ba0e046768b4a82bb000c0758b53036603545a3815d169619645a88cff18ca42445968b4d16923e842a9885c82bb02b40d98b47074e16241788ca1169903fe068800382ba03fc075802b00060be40d6802b03660c320d6c3af0b1606cc8d8867d0f523f6c994838116f9000e3d18595035a000c12d81b301ba0afc5be425b875e162c0af8fdb23de46c20d6c25b03662d62001c3af0006162c0d991b10cfa1ea47ed932907020a7a001c117000618fa0aec0ff01d6162c1eb8013036646c467a8b8481ff03ac07f815d01aa0be42b082a682bb03ac0ae80ff035a00ac06a859505ae12bca50867d05aa165484880dd17f60a6c5b1884f165d0a6e1eb83a712d20fec5b98b3d112217f467b836d039a2c9a0d6c0d503660f5c2ca8b810d5e12bc848867d16f213144a340ff82ba03ac01581ad05360be406a82a701fe35a42d28b3f18662f42153d3ef17410a6e17c829a835b06cc01581ad054e0b5e2ca82bf05e20b565d5862b04b50afe5cf862b16bd0a9e0d981ad05350a7e2d88c9f192a2684432429b81aa06cc5c18b7d095616943cd8d3d14ba417a0d6c1ad05360e9c1d48b2f19fe2d9214dc59512d22e5c2c48ca0835b14442d889a102e72e044328b7a82bb05740098d83175d0576075802b02ba03540098baf17461e6c6808d3c82bb03540d9801302e605745b383d700260e9c5d683fb212222645c8888f0aa62b7a0aec1b302b905ce009815d16ce004c3ae83a706222e6a0aec013170903ae0ae8aff035a0f6414d8173063a03742c5815d01d6148415188b715e1079e5808b090a4222dc4084173853603ac0ae8173035a00ac6b492f3053e19cc3fc85110b160f642c9879916022bf458381e7075e316c263898311da369c7e487871fb61bc479982d519110a7e14d815d0056078a14dc0eb02ba1d0c97941e39612107458041ad82ba0a1a0b9c15d1561057e2ca837082bb06b40ae80eb02e6078c0af80ad0b2a03443398b530b160ebc5a483291659016e1d787990b2a060447588ed1fa20c540df8fdb0f821efc02d87a70e6e1ccc338870f122905ce0ae815f035a057407581e302e630247ea88eb18b60a6c33980e923c21cc4a50879918123f544758c5b1122211c00683d703022d6c59a8b6b171e0eb463d86f103da2de415f854d0ff20dac1ee8af68537004c3398b9082e7078c0068511035a05740758ab90ce621540b98ac9156a0ebc0f641e39ad203aa0d6c15d196e03aa0aec15d01d606b414d81e3169602b436b816b063a2d4c90b87af1271078e075815d035a0a6c1ed8595181221344a887c10d5200ac0f1829f063a0a8e2d28d0721ba22ba14fc0e923c21cc4604884d12a2476c5cc858b0d7e4d045bd854d0bbe10645b641e398123f5447588471fb616543e285f1063a078c90b8d6c8537004c5aa801318123f544758b9b0b2a004c3e28aa1063a148449d41ad82ba03ac0b981ad15860f6c4f0841b0a4210ba0d6c00d15822ae420e8ac882bb06b4075c0eb161e05740af829a82bb0a6c0ae80eb053e2bfc28884cb13ae285c4a8867d111e) (q (ReplayFast.packedGroup 6 0x16d462f40d1802600345b38065175e0ebc015800304be2a0c9b28bad0cfa132ca2c4065831600ac08b85b103720034001802b022e255c028801316820f146ed8bad099601945bb80d1063a03cc009800d16ce2ddc160902d1bb62eb4265800307be0eb43cd85950302045c2dc8bbd11d603842d28c910b0e2e443838257110a03e459580a9039a022466940f987be105a068c01302c2034417940f38b1203745cd406580260194068c5890bd22e6a032c02b0026000c4ab8b411bb62eb4265800d16ce0eb402885950b7223b44348065070a034459581cd04f219f492740d191e220544758fd500060f7c2ca8369040609340c886470ec61bf2032c0131bb62eb426585950b7223ac7ea800d16ce000c0ca819301c205640328b2b0193073476b406586d24f42015c003005603e403280d5034e04148918b0b1c4a26d412540c1843e0baa032c0f300ca03e4064858b0181032607980c900ca03e4068802b001a000c085892f018103ce06880c900ca03e4015800d0006432c079810b81aa46c408284ab0cfa042c26d86c5083e2be4097410b96c62e7c5d583a7192e3892079d0cb079e000c36b892f17422e640eb841b0aaa057a064c06501f2034401581b317062df406e800d16b2000c5bd881103ae27f2032c0f90056069c03282f116150196015800300ca034408583cf0b2603cc63d88911fa248643e087310d520f14841869101aa34f40a68a730e522ffc0648857212212fc35c944900521c6c2fd40f38056000c0fa80f90221019601580f900ca16241788b9280cb000c015869b01f201941788b9e80cb0604068810b079e00ac06a800303ea03e42c98799053204441d48c7b01e63d944488817098a3f547e881bf213640bc90c87c102b2038431286ab0db61b740ae8fd5205e038484d81590a9a0bc4091806516dd05762c983cf0f821aa460a92190e623b2410891230c2504461788b38821700ac07c81b305e22df207cc0d1005600340d98003034e0be407c810b16022c145878b1105420f3c2c581e3160649441a38afc821703e401582f901a2003406a800300260f6c088815d0cbe0d1c0bf909102be154c085858b17562cfc2628d1282bf2e3c4978b8c82bb03e401580d1001a06cc5ac825b1705044607c802b05f2034400681b30006004c86581030cbe0f940af817f022205720afca770156088a081c00d0c222d6207cc02b034e034400680d50366000c06483c503ea34f407c8b01160a2bf426182a10f8a2c0c58491b10e3e2ffc394814d0d2228fc0af40f98056003400180d51a7a0f1406880c9294203e438f908317fe1ca40a68691020606945ab410380560354068800303ea03e438f81b305f2003402894a117fe0f1439480c91a7a01ac0a690830d22077c11c81ed14e60e9c1538b730206083c14f8b26854f0f6c00181f50b260a9c63d889111323f547e8888f213648643e085bb02b21cc435484c5145e07e2153c3a700062cc4081820f152e0a7e1ad882883db528400681ed047203cc0b9810b8006042c98a423987b6154c18a909119822cd20f6c00303bf03245b481a5838e057e0c68a3481f303441ed802b01aa34f40a1800303ea164c00681b3002603e42c48b5d16f612e459b83e518f6224444991b1020a12ac7e8886910ee19f451f87bb00ae264c590835305c503e6006815f119603e40ae854f022203cc0b9c3a7165d05761ed8b3701e60c54660411180061f14085c64511d503e628885b116f6268426a91ed0955034601581b30006004c5c280d11746069c58983cd01f22ebc2c5810b1682494426d8bac8217000c53b8a7f0156092a07cc02b002603441788ba281a3004c015800d16ce06cc5c283a7000616440d382f916262eb40ef83cd16ee03445d7858b1a2a4944567936881a300ac0098591001a2d9c0d98b85074e069c58981df16ee0f3406a800301920f140fa8d3d168201440a18c7b112622644348877111e1f145cd908300d619f40818515165500ae01580d1158606a455880f9159203740098acb02162b0440892170b7a10ba07cc02b01a219dc55a83b70216003400187f100a250e462f8ab281a300ac4ff80d1156a00ac1db80131596528455d80f9158217a4564858b02be3f6c11c88ef158d03e608580d1156a000c01580131596528455d925d156607341b583db076e00342c4841d0a9e2b240d287f100a2083c93b8f05190e1dec07c40d1805627fc01580d115821ec400183df00262b2c00694a11fa62aec10180df1ab10346015800304be0f7c0098acb0f8a23ac0d4920d156100ae0098acb157a0f3c0888ac90b16034433b8ab524a200ac56340d182222b242c5801315962af41e785930216000c28882a101a22aec5608173156a494456381ed15622334559835b02ba0b3a0f6c11115922af42c5801315960f3c0b98ab524a22b1c0688ac10a22042c1d3815d03d905ce55e80d11582004c565810b05422aec0888ac902e60424558417380262b2c08582a11576162c1d380032a122acc1ad864d1122236a088c01315962af41e78593022219dc5618ab51b062b1c63d8891113231947e8888f15821f041b286a9295e2afa088cabd000624fc55880d102022b02068c0131596042c1508abb079e0e9c00185890a9e0e7451b91f906a60d6c39886a90f9e2aca060c0dd174100ae00186c51586) (ReplayFast.packedGroup 6 0xac08b80030532266c59981030b9a19cc5828b79119a2c7463b80a9039a02246eb40b180ce00245c180ad876e23ba033c00900ca00ac08b8003053202c403380c9015a0a841aa867701da2eac4de830e815b19745ba4067801201942c9802b022e03440728067005601942c9800901a20394058811701f22eac5b980ad098e2e340d48b0f2942201406e897b1a122e5a056c0091756034459e89bd005601942c980e500060a642e680ac81f30344058800900ca164c01581170026132c07c858b1aa216e459888ed04ca0f547ed88051cc2485c39887df166d03e60328009016200ac26580030b26034407283df022e2cfc5ba83ad01f220140d48b1101ba432c08040f980ca02c4004802b0b26034407280c180260302068c0b100120194006802b022e19dc07c84cb01a22d945ab858b07aa0d6207cc02b022e19dc058806517022dcca5080ac81a300ac08b867700ca164c00180130996037c068858b075e40942dc867d11d6404c7e8836e81a300ac08b86770012004c5c180c190ce286a058c00900ca003401580b1079e032406080d111263f6c0768bab0456351c90b84c70cfa2e5c9ae8b8c81db003403283cf01a2226444788911fa23f5400485930056045c506892f13d6432c2a680dd063a0c0c62d8b1109b22e3a064c00d0cc103062d880b107e600ac08b81b90cee002406084cb1756042431f40c18b6202c41f9802b022e06e40048065018208ac5d540c180ca0f3c00485930056283408490ca8163002403285930056045c07180e500ce00ac03285930012038c0728117000602c426584c7167a2e340d48a89161e497459381cd01822014648808d031d03065d583af0b160d0c1c940b1805601942c9800901c603940588bab137a2cf42c5853b015902c601580650b26002407180e5022e03040d480b1090a2012058c0650b261e6401580c90b160ebc6a890250b7202c457e40c980122c440048b3f076e0194006800324ba16d40648b28818300ac03285930012038c072836b219616e44768fdb035203046a89217166d030603285930012432c2dc88eb001a000c59f8b1124ba073c0608b2881cb2e0c1448b8081c7000c02ac3e50782097c4d2819d01be0a3468e80ab00aa41240ad4067835203b2017c00d03c62c42004cd83005e002403280030056045c4ab806707e60f142d880e3063a34b40dc40e3801a0f3c0688899111e22447e88c5b23b607e2033cd83000600ac4ab806500120f3c1e2800d005e034403384cb098e10545c640d198f605cc1fd406780060f1401790830d221ca438f81c7031a00a41088bff0056045c0328009079e0fcc2c985b1112222647e8888f0f8216ec354854d101205340dc831f056d00be00480030056045c4ab8065079e164c006802f0996131c5b18b3d172e2e341d38c7b0b1222448498fd10a9e22e418e402f8012000c4ab8065001a00bc59789bf16b900be004800300ca0f3c2c983a707f622447e887c10d5200bc2d6941a805f00241f980d08013360c1e2800d0006255c028800916c62e0459e87f12872317c5934009800600ac08b8957078a1e6c0328593001a132c07c800907d606a45ac8b33075a00bc18e85a91a5a2dec2c485b911e220dc1e38539155a34f2017c00d16b22da416083d50f361e64009836f0e76252c4a88e61111e15e42c48c5b0b76201c5bd8b790a9a095c38f84290209002607c802b09960f140328593001a045c00180d10bd21fc492794390c9250d433e800916ae2c045ae94a10b12038c18e4009a4ee1c2c015800d0006045c4ab805100ca002418e802f15fa317c57d402f8056132c032859307b6251c354802b00ca000c4ab84cb01ca177430d800d00a21e6c2d2844f295e297446892850822081441a88eb01c200bc09285bb18be3d247a9847700cd03962c98b370b12038e22788e88013132c0048b0316120f5439d8ada8013132c2c98799002606041ed94a1097226542c484d508aa153c5de8935115a051c0a280e501c60022080d257207903e600680f916b20404085c1a91601040600680030056132c03285930bd20dac3248b5d042216246a2903c81f33084001802b022e034407c80d100060404288802b09960344001895716660034028810b01922c72085c02b0006045c3cd820306da0f946a993190b0e05a491f950b09c503e63de831c81a3328c01540ad83522c3a032c0030026019458980ad28422eb2056c0d1002602b45d7858b00ca2c4c006802b022e000c07c8677100a2d0420787bd154903e6068802b0996004c0568baf0b160194589800d16ce000c2c890890b7235441e488f716822ddc40b855906f20d6c59540ad9b06004c015811701a200343cd806516262eb407c831d02162a944968d2d0159042e015811701f20c74009800300ca1ef458940f98056004c5d6800312ae2d04068800d16ce0eb41e2879b00ca2c4c1f5859104ee2e6c38f80f916ee2a941e48cfd058224b450688910a9a154c2bb8579172222142148257020b4eb428340f9878a004c0158bad0006255c5a080d1001a2d9c13b8b9b21061a443948bff00ca2c4c0e380f918b610545c840f9802600345b3800311ee205c4ac8b2b0d922f12068c013202a019601581170b62062c0dc802b0b2a01940098baf001a2d9c00183df076e03445a08d51175a51d43fc8b2b01e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2e60a9814d07360dc405c8a5b0b520e5c5564153829a0dc405c837d0b521114290856901ce066c2a1854709be1da42e5414d829a015c02784aa829b0dc405c8c550b520bfc0f0814d0b0e15a4007414d86e20bfc05c90e117f2003c54c40b98b52135c2b18153029a060c195838d03c2480c05c438d82a60534195818309ae0e640cd80b90c5201aa1c4c697191e068a1c2c2a702b90e0615382ea86fb069c0ae4371834e0baa1b7c183250e17821b4c43509510d9635087cc86b70c64254428b879609646a4828a86b307a41ad819686af0f3c0ea43518cda4a9a1a3c2a7037d0d0e2cf856702010d0636c83411f321b7c7ca43418db20d0436e8f9286831b6c36c432d8652119470d4329862a03bc23d84631c2103be23f847d01dd0c7e11a8930862b34cc763848108d63ee2188c46704c10c3e9e680a4861b30e41ab8b588613371c6e584711b990c0e29390a485ff135c26f815685f33dec5308f72835f06bc0d642f38ae204020f3c3cd25724daa091c5650245078e5b181e3135e079a178c3b1278d0bae013815c85c74d7460b41678b3e3a0c0b384c085bb174493c42d987ae03a443993e085af0e7c05582fe85ab009c0f442cf877a34fa048c091103e231413042bf892a013421b40038006100a15bc003153d0a9e0018a1e853f000c56e429d8006176a0dec0030379031600180c48537000c639428980061f0a073c00301cd09e60018a808083000c020427780062c3213ac003167509c60018ae884df000c5df426580062d3a130c003099d096e001855a8497000c26942398006155a115c0030ab9088e0018c46840b000c63f41fd80062e520fcc003195907d60018bc883db000c5bf41e980062d820f3c00318dd078e0018c7483bf000c5ce41d780062dc20eac0031751073e0018ba4837f000c5d341ad80062e2a0d2c0031861065e0018b24832b000c5f5419380062fa20c8c003176506360018c0082e7000c60d4171800630720b5c003182505a600184d082bf000c266415d80062b120adc0031895053e0018ca6828f000c57a414580063162092c003195d048e2cd89e4822315ac287410b9ab608c466a410580ae248a081c75920e504063f785c481f31e7c3d0802881e734ac29540ed8e760f5c1a8832d04dd01960b08fd510f60192072c6031121038e0c0827481a334c42e980d114f611cc7d840d188fe4de2064cdeb1e66047c71d40c1823a39aa058c3c104ba286414640ad8b1a4942047c7471821016e1e4805a80cf167c2c34065a6aa4f54191405b875e0fdc4d8857904e101161e788bc804f000c013403988b2023a017c0e907ae06041d7879702c20b0439d9355032e211c4258849100e21c443e829d129d00ae1e592d127c100662cc8c6a80271fcc6c8400d8ea650aa004c5a907d60f143cd85392632075452e8587082205c40fe87010e3a1374258860d0439000e001802b022e0034032800900ce004c5b2858b00322d641e78a83165e4e7c6a384c70cfa2d6c9ae94210d8a52bc5ae8b010b9e0c7200cc01300ce0194006802b022e000c00c8b57005e131c5ad94210d8a52bc58094a1063900be0328013001a000c0338a83165e00245b2898f0dae0a642e6810a803302b4033401380ce002401581170006004c40280178d8a0062009c02b00ca005c009802f0b16000c0338a830072131c150841d00b62db201cc5930b724e7c47b8497166100be00983a7002e002403285930056045c5ba82a106aa201447c86a9005e131ca578b8e805f004c0328593002e00245ba8cfd0056045c1508899111e201403385b90ac2432a009c01700ce0024032802b022e000c01c8045098e004c40280b1005e06a40a78b06805f2da41ea802e816300ac08b8009002620140018067007201941ed802f0ff21a22017c0dd0359004e022802b098e019c00480d1002606a401740138072107400b80450056131c03380650026528425c805b8ce62daa022c039075e162c033800900ca164c006802b022e000c2dc88ed1fb61e9c90b870b008a19dc402805b01620f7c1db81a915fa51d43fc80f315f502c65bd8b05254616a4007905080b7162c00183db19662ef2022c8eb1fa200e42c5801700ce1b5c03280030532004c8ed836f03522c0c1ed805a8073005c03380090056045c0018b83008a201401c84c7029e2e3a01cc0090056005c0d48b1100ce000c1db83df16ea01942c9800d00722cfc1d6925711d616e42dd94750ff2432c638854d03d2317a022c009018100e60338a830005005e033800900ca00ac08b800301c6005c01c8045100a02c4a10800d01ba079a058c3f3022e24fa022c02b00ca038c00b80390b1625f4263806700060114a108067001200be0178673160d011603280e3002e011401cc065079e019c36b80090b2600ac08b800305322cfc63d889111323f4444787c10d5202c42638b8f284252bc588831d02d600e45cc40b1801200ac0328593022e16e4865826100730024015806718b60a6a00bc067015a00ac08b8009019220140338003002e131c0a78b78802f038c599899b0056045c00480c9100a02c41d7858b00ce1b5c032859300060a642dc85cd11da2c147ed80390f4e485c08681070e16005c5bd40c980ce00ac06484c7015a03460338009020619cc5bc40c980ce02b407180b100ca019c36b8009001a) (ReplayFast.packedGroup 6 0x9c01180b7031206ac1008859055a408419e8ce4828302ac02c80f30852185c05781f1028231540ce4201877a0bec0c441ff9be237d436e8df88283190c05f80b50106009408189130169040e27084b7111902be02c80af094e020c0598025022e02ac321861701be248486c8a4d03fe009c0a081ab096e13848348b22815f02ac02c80f308b207ec10f86170c8602fc6878289040202ac081805901e607ec30b8643017e121c10d8eab015e045c11b8083186a0814066871d12ba29743b0831d0a363d7a102c0590c2e46fa081c0590156185c32180bf1a1e0a24253859f020612cc14b42018402047410242979eb21b7436f8f74851339cc6fa811d1ead09f6055842901e509c63799335039d040e2598102843707ec02c80ab0c2e190c05f80f308b2087c687821b1be237d4100c4a7040237da10dc1fb00b202ac30b8643017e03cc24380af08b2087c687821b1eae39bc02e81831d0e4644410882311ba2434115825b0ca613942768511094e3d747ac84b3126d086e0fd8059015603cc22c821f1a1e04747398205894e39d4100c6df0ca62424462815e81833ccc0608dea83ff04f448940d181a2128c00941f9a1fe052403b84e10049052618c8427029103f600980fd127a33620fbc17b05363aba0f0c1b302b9074e0af829d1186000496e41bb9c5a4f7a0d7c36727bd06b61ac81ec828f075c1aa81e881df128407780128227127416280128013051c132942103da051c132895704ea06b40ea83cf1536224400485ad02263f4418e8597193a1f020d6c1471bc609920a3c15d1b06039c0f682eb03d207dc4488fd1028e1f640ea4147839e3fac004831c81eb10142044013835a06dc5bc81ad036a004c5c881ad035606bc07a8147157e2e3c58389c70cfa1a149b38b34835f06b43ee81bb01ea18041f48b6b243a1f240d741bb94aa06b20d7c3cb16b6225467e835505822cd44498d4d1a9e1bc20a3c1ad035e06ec5c687e70356051a07ac0f51691063e2b3892681eb063c07a81ad137606ea0c7c1bb07da06b43008b8e81eb06b407a80131722063c58341bb80262e420c7d31902261b4c91590f88027004c0e98b06802707840c78013171d063e06f818f26ae08d4491418f835a06ac1d581f90376063c6348bc31506166c6358c3e83f3074c1d381bb031e2e345838a830b3631ac5a441bb835e2afa009c18f035a004c5c6418f83761a940c781e183c22cd20c7c1d30d4a2ed41e78c7b112621a4448886d1fa20ea40d786d7035a003c3dc83f30b3e019c0c78bbb1fd635bc0ff80e108220d6a0c7c3c5001e215c20884a9095619f435080bb01b6033413e825703f22dac8ed8a11031e2974100871c83f30f941d189a505921ae41b241e1879e05f40d641bb971e20fc44881ad0376074e0d581ac83772a1458341af836a06b20bec76718f5051e8bf8c290b42003c27c942d09ee12aa092c56d0a1d03f618480fd1d2211fc74940fd88f211cc74b40f5836a0f341d583f31422166455f8fd900320fec0708b491122167c54284c10da62e42030c12500c241c4a03812500c241c407a80ef0a6e453c0dd8d9f1b5611f466f40f581fa0cd403f9037035a295c0ac81f3066a018407a807f01fa086c5c881ad123e0d4c1a1837306ea051c5e38c791906166c194414786a6051c191887f109a426c583414786f60b045e181e118c103f6030864301f9049619a807f047a2f7c14b94ad00c1040e37981ce81eb018419a807f0b4e03d40818d1b024903d62d3807f120203d409e8176824b018419a812500fe169c08183730435049603081250b4e0cd41f193950f3a102c203925b0fa60aa419f412580c20cd40fc8125028e249c0dc414799de0022092c1a70b4e1e7403f903302ee04f407a83ed234a074c154891b025d018619a812520420184614876d21f10186030917f066a0494810806100fe051c925829720e22524251864302fa1db43bc82cd085600a20a3c125052e41c44a484a3066a01fc307891102fa04f40334061824a0cd48108061039e50840bd4061824a0cd481081af00fe07cc1a986d7028e0c74030817d02f604f42d6840b053e1e6c2c341afa0e20cd40f98353223a039c0a380611585051e0d3817a80c305640a3806104e10496838833503e605641a98289062a128410281251e0e0a2483883150942081419a81f302b20d4c5b58b91035e06c40308a1086530eac2004205a0e20c542508289066a05ec0d6899f120107e6838833500fe1f840fc82370dee35846b941f980fe2f7c81c8cc7246904960fc820500c2049218ac335047a524c0bd81a703410a26838833508b203bc11e872a850f0284a6980a8842f1f9414441e18b3610020d2c3ab076206920e2c0b91009066e1c281be82b7071412840ef862a0ca4077832d1c1d054e82d8eda829f03e410e414d9eda1b6c7b740c59e6e3cc40628e6a828b1c241668178821f0edc10b40c38186056c1ec814e81870f3c1e581448173002429085a9001e0a1c52e85870d6e1af426e81a300520da4087400983520df42d48009053e1e741f780b90a5e297429480f10672137406d80c2817306a41be8009053e1e743a585a906fe02e429b8586817306a41be8009053e1d2c1bf81991af10026632837101721ef400440b9817234f463285010f3616a429c914f01b62974208832b06b5)) (q (ReplayFast.packedGroup 6 0xa644818e9c847304e411c40699dae02ec024833f01c244240348261000d0cb60248ed7067e045c273812b1cba01a4130c4451da901a6034826106590cf646e825a8093144427380488273404419e40498a22001c0388ed7067e000476c808d068a3b54247848b096e3b6c7698edf02a6010430e85031cfe38ac02480b3004a04e44894345867e000476c85170a323b8c74e8393043e0e541a2803f1d8a2184037862d06b50e560008ed90a323a742889153000d0e4e0008ed90a323a7428880070342461a19fc0011db20cfc76a82c51dad0cfe76b80011db202340e1829d1da64bac76d415f9dae054c0af4339a03247d2190c621064100fe1858345007d0c8612d8efb0675074e2749139202208aa053c6670ed2039a021c1bd1dc500fe89a8ec4803f19d401f40018726010c769801f00023b542468dd7006e431476d8ed7014e241c80d909e817f187425b8ede814f02fc05380011daa431476d80431da617d476b801f096e416c76f861d067d02fe72e801f218a3b6c0218ed300023b542468dd7014e109476b40a7803e000476a848d1bae3b5c8628edb043e47d41198ed1014e397408e8c4902b9029e76b80f720b6073c3c286f68003010c7698ed7218a10e408980a7000e000405f81271c5502fe00090c51db602fc07b905b03a502fe8628edb1072227c8548621003e3b1403783388003431476d8621003e087c05f8321120e406c19c8001213d0c8610f90c529523b6a05fc8b3121a52a2053c569003d010e00f90c51db6124c6eb883b1da209541198196803f431476d801f1bae0aa476b401f80863b448628edb011a3b5c18882d71da63b5488d804d0a9646ec03b8ee1014e3b1477186fb043e007c0038549096a13da00fd0c51db6188c28885311d3a007c19091728087431476d83531dae0c4416b8ed31daa446c02691bb00ee3b840538ee30df6087c126861f1292190c89f8511017e3a7430783171dba1d0436f88e10085098686182608727170c772438d8c4e18b476f80f71d890e263bd8150847b08f411f80ee850f0a1c068437f9c5a0e0a1bdc1cd04e90226044819686d315c42e240e581ca0a3a1b2c63b20b10d6e4598338807f18e401f43599eae0b147a743479c82389c28c8e3c86871164325433f88b2193a130c45904c1096e22c825a84971164125433d88b2108a11cc459047108ae22c822a86771164220433988b210fa19ac45921550cb622c843c86571164329415f88b2057a009c47700250ca623c8012864711d400940898112004a18fc4c900250c562398012862311c4009430d88fa004a184c55100250bfe236801285fb11ac00942fb88d2004a171c46700250b5e2328012858b118c00942bf88c2004a15dc45f00250ade22e8012855f116c00942ad8902004a154c47f00250a7623d801283a711940e941af858606ba006c3e50019085e6f38216852f16941c4427d823a0c42138cd41063d02fe07c80be84d30e5416b42378c120afa112d21d0701087602b843709f633ca10dc3c91949081661c830d1639080650885e9100907ee508802d1009078e738880f1cb1070e2378012831f063c05c81c3155107466c187d901cd016e0a381e904ea07f40eb871100b5070e93381c303a20aec0f641d184ea09940e881a7056e09641a381e324d2073c3428ca503d1078e0eb81a7056e0744153817f04ca0d1c3ce945703f60fec0e782a711263f6c8e88e8503c5038e07181ce83f7515c0e781d104ca07a41fa827483e316340fe41d183a21e743be41d1831e0baa0a6c7250fa105067998f390dbe3cda08ccd0102b904563a288a681eb06cc17540f38a66146428b8eb4815f3aa4299851b1ea1006e05781350ae2045404084a300ae009400d8c5503563e2c07a859d01e61e3a00dc0af022a020409a85710946015c012850500361e3a08ac57101dd006e00d81ab01eb04d40bb87531f1502be6858135015e0db407a40af826a02bc07ac1ab1cd102be057875303564cca057c1ab0ae21e3c039813500923e2c2ce80f502ae0bfc5338723089602ba07ac0731f1616742b8878f1a1604d40248025077a0bf40798583049a082c19d8269044903ce392844b0a6e02be07c8586812302ac04886170c8602fc6248091015e057499a80af02ba02ac079811501ea04644c09422823302bc0ae859f015603cc24385c503f61ba44ed40f5815e05742cf80ab01e6121c2e28115204202442f186750cf24a6c25780bb0156072c17182c901ea2af455b81d126ca2ad208ac091015e02ac02c8617022a190c05f8083094e04bc48e815d004a167c2c384e10ca24cd208ac09100b2020c687811505520abc0559365154e046486c412989c2109a08ac27101f73d6414b814c8123024415680ab00b2185c32189130666138409f810302820872048c0ab01e6111404884a70156185c02c86430106244c08a80fb004a040c2f390d8822b02ac02c86171a1e07ec0798237015e09f432189130122121c04181f3022a008c91f84e30dfe1e3a08ac15d01c2009408a84e1020606c41b28ac9156a2adc9d88abc812302ac30b80591a1e07ec07980af08b2087c32180bf0106024425780b3025200940d58a3a812312dc37981cf1eb202440ff4141877a436205bc5370a7a161a057c0ab0c2e190c05f80f3015e02d408b848703f6020c0a085e7077a) (q (ReplayFast.packedGroup 6 0x267401f800b175d00fe0288b85007e2d040ea83ab1bfe224c7ed859f26ce067406f867d0d4612ac91c821d0b1a26445cd403f80be2eb401f8b5500a22e141d481d500ba2b2c00c8d651745017e01f8b5500a22e140058baf03aa1a14034403f80a22e1402f8b2b00162ebc1d4826d079a075402e8acb00c22eb4342925118f615d42c68893112e31345cd8fdb102a167c070872f0f4a0dfc260870b007e1aa42138b670dc610c40aa8111063d017e0058baf00a22e141e6805f175a018c0568b9a80c701445c2800b175e017c5d6868503aa018c5aa8069938e2582031c051170a002c5d7805f175a03745d1859903aa167c3978685075209b40da8acb1fb23e840708893112e13047ed88150d5221e421387a50dc610c4385831f03060442030c017174601445c283a903aa167c4cb8e4480bf075402f895516a9017e028805d03aa2b2c6b28a1105b21aa44b9400b80160174565400b83aa062c08b800a80bb06d40ea4051836e0752005c5d90fde50d4519802d044a360c3cd805d22fe26142b693a7078a4894028841100ce1c543bd800b0956052410380db006e4e9c2b8877f02b501760168a331b061fbc112917f130a15b49d383c5244a10443bf877b001609ac0b384ab041a3d6a016c225005a3334027c197009307a413a804598ee00fa016c02d0fde45fc021c3c50f6500b602181b50059010e3f79435044a28cc0f58d83000a3cfc1178221045a3dcc78f8dfd0c6e01d433784951c6d00b63f78d8315662c9c0168afb0b460bcc020c31f1ec100b60168b1d044a2c645198b15075a360c59387ef00822fc4595859b12d2011458b404198723cfa016ca33162a089458c8d83164e1fbc1dc8c21036200b42068b1b15f62cac1ef827f162d00fe0e68004807b0aac159851b0a2e3af201cc2db1d3100de199806702521b3a019c2c70e320542003c783000e37f2018c031061a0bf47a540319bde0b146f8401f803e0c340098f42803f37b40e18df0800f0c347b04005800e375c0008ed9007a3a7402f801f1da200cc76d8255055a001418583131d8a45d476a8519064100160038dd7003e3b440198edb0466000476c82ad007a3a7402f8005007200f474e80331db6007c768881b1fca228476280071bae000476c82ad1042237412d85191daa095485b91750466208c486832b007e3b5c06886df02a63b74365860f038d00160038dd7003e3b440198edb0466000476c82ad007a3a7402f8005006200dc7158ed300823b5c2538edd0dbe0cac482890b121a20f4441882302c60d841af92b5074e04740f34041a2d6096a01fc0071bae007c76880331db608cc0008ed9055a00f474e805f1dc6195418b825b11b2237c41e882502ca001401c4033803e3b440038dd7007a3a7402f80011db2209c7718655037a0c5c76a803304b6122446c88df1da63b5c7f2883d104a00dc61e813302ca022c7628e7f0262047c08e80831c56397402788f48067001c6eb800100ba3b6200fc0071bae000476c805d0086001c6eb80611cfe00cc01f8ed5007a3a7402f80011db23b6c0208ed31dae012432a80630072208441188dd121a08ac19584ed0dbe054c770801f1db901260038dd700c239fc019803f1daa00f474e805f00023b6412d88d911be20f44129159009200e2030ced71cae0182031c21f067101860038dd700023b640218edb055a00f474e805f0caa096c46f8825030638ac018811f01150126185821f0a45010e0008ed9000e375c02e803f1daa001c6eb80011db2122476981d31de500fe0038dd7007a3a7402f80011db20bf428c81bd04b63b8c46c90a9067618843b88eda807b00fc25580011db2001c6eb803f1da6004c01b8043000200f476c4043827208aa01fc0071bae000476c805d007e001c6eb80491db6122476a8ed700023b64046811f023a38ac72e8053016601e4012813d037a019c0538ee2807f001c6eb80491db6122476a8ed70086000476c81bd256a3b8c40d881f10423f9446288dd007e09f412d89291cb9010e0038dd700023b64021805d861a3b5a021c21f00923b6c0038dd709123b540218ec5044e3b4474080071bae00040de8ed88087012476d84891daa001c6eb80011db240e40214049800e375c0008ed90c8e012410f91f5046640e47688ee3231606f476a404980922434031805c8093012403080071bae000476c82ad0852191c046946f065617cc77084a1016e3b5c49b84b302a5018600380010c8e188c30f8ec51dc6018412a903880c7001c6eb8033006241bc73f405d9192208c0038dd700023b6415686470072017472e806900c63b52034c4b702bd0126323800700020342003c33f000e122c76a84951db618840248001017e3b6201ec4eb0a59001e7698049067e000476c803d1c5601a476a8007017f02fc19e88b0817f012419a833e800f000419f8ed3007a38ac03484991daa18b4762824122920e34406800680d30cfc0348445000d01a6037833f091e3b6c05f806880df01dc8af406980920cfc0008ed9043e220419e890a807b3b4c19680491dae0cfc0008ed9007a01a472e8071047213ac73f916f043e01bc2478edb1072406c483832b13ce054a037ced3065a01a472e807100023b6419f8049007a08e42758e7f22de087c76a849917ee09047688ec500de18b419d88b510c644d48e488e70616) (ReplayFast.packedGroup 6 0x46c406a86e9095603b486c808b021e027c3c281d904aa40848db410f89b6107a04fd0d9007e00240ae809f0136482c06e829b02f6017204fc24f204203ba045c09f01160d449628785204208f2076c0d504e20b3c56a8bb10509016e02d800902ba03a60ce80e71a020e8468c405b83da00240ae804f1ad6039c06e873f04e2016a073c03f00d5031e125912d256902e67998f35053a3cda027c009033500fe004837c802f0d5c1e683cb0792031c987922103e9002600b827701da005c13b8009007e360c02081d503ae045c0f682eb03d20a840e240178082318c00181d50b36062c0048117002e35a413282a304ea03a41f3400980120b5416880e7039e1fc40df800300320ebc05c827707b6166c06e81fd242e24e47e892130f7e1f0413287310d520f7c4ea804f0eb6495c0eb400983da039c1f98009021b01043fe400987e6045c0048c3a804f537c2b78099004d042606e8b08820f39dc08e8f5c81ff394c08e8e8681eb137c2e340f3855a0a746f840eb9bea3d5c1868f6281af0c3416281c31c05031e137803f0445030e13181c7225100fe01f80d718a6000c0639421018e360c0df8265018e035c6c180f303da03d4175817f01860fec44988911fa2314c10081d503d209d42cb87c10b5a096435484c1054a19f407540f5818e25d406b40f38212035a063c1a7018e0572078c597079e0ffc90c40ed8172000a06bc1a9034e0bac0f481ed0372035c00481be81af07f402081d50e22163494a402b8f7200aa003c1ab06e2069c0d58007009d02260028089032d001e00381ab02ba06a40ce80df1ad226445fd84ab069e0a7a003c00701be06742d68a8681130dec0f4400798ee06ac0ae8089015237c418f81cf042a065c6f0800523ea08846f58787000e37ca063c009053d02ce05980bf8f0a1db405740b39e6202cc75340af81e602ba059c5190a3e3cd43b58f3c815b1bcc07d81ce814f3d247a982b71ed5025e4b390a6811b3cbc79882b71e69004e0098fa71c0a0bf47cd4013811a004c15f8fb6811b383415b8e148117027c2be407b8a821da407740759d820c5475d40698ae2126a032c78700f501861f289491e423e3202fc05f1f663f2418a8e1c80bf017c7d7830d1c15017e0e180131c3101767578eab053a3ab200fc01f1e8a3d5418a8df280ab1d4c052402f9e923d4c15f8dfc804f09ec1fe4003836e077c015800303ae06a4a508276800706dc0308003138201440db802b03660574628805504c9000e0d981b702ba077c015800300a206a413b80f518a25284027826524ba075a001c003036e1fe401382770b5a03fa013c1df0ff22b340eb82750bd206fc1d8802b0f3203d40f482c1064e03b41a9810f04c9000e0db815d03be07f40d483b704ee00ac3dc805d0ff223cc0eb829b0006009c6c181bf00560f6c0ae81e900be00bc132405f89aa1a1c184852480bb06dc01587b904ea014402e80e70fe206fc1d8858d0d0a1ea43ab893904ca3f44992873100063794515804e80bb06dc028805d054e2fb40ae81d500be09946288061835209da02fcbed03aa0e040d48bfb02f609dc92e804e80bb06fc0d4805d036609dc0bd805102ba01541328c51003101760ef827702f6014413a86850366057417581e9009e0174132925d0406002c078926f027a461a02ec18107ae09649f0890f108d014600c805f1756014402e405f839e01445c08019079e2fec0d58b3d02fa2c3a02ec1cf170206ac48b8b0e80a306dc0e740418f72006201ac2e100690066005805d0056267c0da85a113021e7417681b7031e07ec5f8801916622cb455a8afd166616640748e2f165e08946268b3e8033063c0fd8bf100322bfc5a38b4503ba0584717935916863f54112889100a22d4a00cc18f03f62fc40bd87e31302070402f801916d22c145c08161063e3aaa00cc3a90032010202fc17b21463ada020c041161d00ae02e800b031e09dc0ef806104ea0114132806502ba07440df83b100be01a40f682eb00560b64a72814680d309dc132806502ba07440df83b11bce017a032c217054e06fc132827703da01940f4838b039e038c1fa406584ca09dc032838b039d019615381bf07ae0192022c27504ee1d240df806926e6073c03a81ed079a0114032cd41015a07f2022c27526e6073c3a481bf0d0a0fb40c781df03d201940eb82e5008a065a032c3cd05820d5410d8cfd04ae01944484075836601a2035c17b05363ada034d38d031e077c13b81ed05d607a4717936f03ad0186005805d00c20794031815d1b7e039a031d21500c336dc0df818f03be09dc132806107c60fa40f681d722b63f54448905c80c3018406b8db7037e09dc0c781df0f3a018c3f281ed0756079c2d58283018e038417680970bcd018e03080d71aa901861328db7037e09dc0ae82eb03d20ebca31805f831e077c2cc80e718d61f940f6405d801600fe01f8db7274240a40d581a7037e09940ae80e70fca07b482e8027112607a47ed9217042607f2028c3ab20ba32041fd403f807e06ac13a403f83564e840d3815d03a206fc17581e9039e039c34287e503da00fc369826520ba0a2c1e582d2807f069c0ae80e70fca07b40e881bf039e1a1417581e90b5e0fbc4b888452712075c02d81470e621d8410d83f5147a0c9412b826502b207cc15e8107021a01ac16f400b83aa)))) (q (q (ReplayFast.packedGroup 6 0x3cfc00b802f035a3e1c0198009070a43e43fe4033805e06b4024803b0c6e42dc9ee8f3f106202cc0ef402f809200ec31b8017001205741c2803323ae502c10c90b727ba0b0c67d87fd005e2ec4069885a8067005c01f8009070a012c01980450ff900ce0258049007618dc79f83bd04f200cc16183e50c0e053a025c00902ba0c6c90a805a809300ec31b878322c601241b387710f0e45d42a380e6809300ec31b916306ee0cdc3c3804b009242dc05e80af03bd012e8e680888093012401d8637002e00240ae92c914e901261bb803b04be18dc33180f907820cc2017c03b0c6e005c3378609005d00ee01d808b009d00ee024800902ba04b40258055076a23cc1ee836b0ed244a4830803b0519015602f804b00120574024812d1b1e04ac1e0866b00aa0a44149803b06ce030a02fc049007e017c3c193d8809f019401f804e80cb0124004815d00ca012c123809b012a04b405880230bce0a0a032c049048e00240ae82490cca012c03281b300b50196004815d01862632025c0490096092400f80630cda01948b8834d22221dbc7a98f6b058a3d82032c049009600240ae809b0cda019400480dd02b9019600f80490012057401f933307a60b2409e8065071e34fa032c04900960924004815d003e026c33683490ec61dbc004815d0a1624c202fc74d07d2063c02f834c80c700240ae81b30012005c1c2810c80bf0d2416483d2809f016c0c7827901ce0a6c0bd87831d4d012e024800902ba46c4004815d01aa005c1c2860505ba19bc24a84aa8093012c0278049239a08d474d404980be005c045804b009e00241c281bf003e073c01f80310092064c0c8818d1ef627c43c187692409017e00b808b0096013c0048385037e00fc0ae867d0c0a0b7406a866f212212ac7168031032206340b583cd12fd013e01f800902ba018c045804f0012057402a91b0809f007c0048a6502b9012e00f804f0096013c004815d0116034c1e0801f0cca0db4061829309220156373801700120e143fe81cf04ca51840ea404f803e29b4004815d01aa03b486c84aa803f022c00f404b84be0024382815c809300241c28173002e073c0ae868527d2064a018d4c70f0600ae0028ce1044208b46f040179ad2005a010c77b00bd007e015805a802f008400b80e900120574024804f00b60d9c04f8031278a012c00f90b700aa08a4032940b0c7a0a5c0564065833e03bc2b482d705c637d202ac3670586195c5e9940b10b604ba00fc367058645c42c780550cce0e3c7f4838903763f0400f404b8ea60d9c161806522e201ac02a8f15071e451c025910f0ad20532018c09f0092008400b804f00b60d9c074803100ca01ac78a8efd017101ae71683670586199c8e5801f07121dbc1c780a480cb38b485b806502263a6c00892b080cb29ac8a34031813e01240108017009e016c1b380e900121b5c01f800500d608bc11680a7216e00c46fa82291e9e502ca40863d1ee21bdc0b488c1118e42a446e806d1d5e4ccc18287771ec60d6428b825a8063005c07480a7216e00240ae800500d6027c11680490cce02345e98df1006204bc0c18064814f0084002806b013e08841168049009e016c1b3858f011a378204fc0490042005c027805b06ce03a401f818d032206540c980e502e102360748021002e0124027805b06ce0b0c01f86670cae4444a05808d013e1dec3b18af7014e0e3c0d7409f860a4ccc3ca408d86ce1da43ba830e80d700840028049009e016c1b3806b013e031c6f580c50cce1e048888237011903160248021002e013c02d836701d200240ae8005013e031c6f58f330dae065c2c790b702560312063c0490042013c02d836700123ccc36b810f1e6e0aa411880c6821f0124010804f00b60d9c79986670f020c3479a409f80920084027805b06ce3cfa035c0490042013c960805a809f01240748017007e1f840c786bb00d5012602780e90091013e07481968043000c3fc82450012057407484ad04ce022200bc0170012136c0ae40178012057400b843b083d005e074800902ba0bbc910804f013e075400b8021041e08441f2867d007e043c857870b0486068c16581451a51043e01f8939183209da00bc02106a60844004815d0366013c33e810f002e024c0d14017834a07b400b83f911263f6c0f89238821f0024437815c80430024010815c81d300240ae80e906da02e4334810f04160444076826a82231a7c05c410f813e013c0748017017219f40d1809312fe07f2074c09f07e619a402d87e10d8102e600491b102b9027e004815d036607b2045c00903c101760688e2d23e900c60188df305c63d3202dc05b0012057407482ef28d2027c36b808b04f2044402e81170172199c2228569010a1264716858e8173016c13c80e90dae00240ae811100ba045c17794690252043c05c8f871406075a094c05b0012057407482ef28d2027c04582790f0a1e047998f370b1e0c447168f2e822f09e436b800902ba017401f91010a42037606e893080bb00fc004829b02f63a9c75587830f0a1de43b681f700ba3acc75a85f30c3e092c8ca83428223016c004815d01d209e40738f3f021f1c4c1bb40e980b609e4004815d070a1ff46b580e71e7e1cfc1388376813f00240ae83851ad21ff4074408b832e016e004805b070a1ff46b48009070a016c3fe866902ba) (q (ReplayFast.packedGroup 6 0x10ac0319163263245d41978067012203dc8ba90b707ca190c04183b3004613843478029084e053c514867b09fe0e940c380e1000a022402881e703fe390c08f8ab08003019c0468001043e03dc041804b238200cc02390b70156297426e80c50e3a448c02b804f00a1018e10f80f70106012c8e08033008e0244046800105ea018a000c21f01ee020c02591c10066011c04890b7090e000429380aa8097087c07b80830066011c255800322be0342000c10b0001011e3c3812c8067087c07b80470066016c88a4033843e011c07b84a9095600cc033800301ee45d485b83e50106023403187690e3a04f409f834a808f087c04880f7010603f48e084ab008e028407b8083238212ac0238d050095024607b8091070503f607e8005045a08bc6fa40fd81fa001207bc0c701ee034a07ed35b1bd5031600180c48027126c00940f381fe3712072c0f31be60aa47aa40ab9292031c15880d2806b00d476b40a7810203ba04dd24100cd022e053811081132d645e58b3280eb02d424582b9068e046c0f140618346046202dc0890087000c059402d820e37ea003c0e5000704a400187870136022c3c280070086016c01680611be20c446f6406185520ca47a1402d8252000c3c387851f6a001c04d80030f0e022c3c2804300b600b400187870f0a3f2a02dc0770261010e00187870252022c0714015825e161c905801500220c0a01acdf104623d5a016c3150271001e00187850f0e022c04d80a5000e003c02d805105da003c03382f913de0b742718015003a482c491845722ba0492003c0430007000c3bd878124ee000c09484a90136022c00384ab01be315a003c08d0f6a034a001c1290116026c05280fd022625240019103006a432405582508007022c04d812901fa044c4a48253025203f404580750032000c04d80491422044c4a480a5005a001c007814715662c745948afb02c2284c58d8b17069a01843a382c909c6019a0a3c08b013604a407e811312923c5207ec0fd00ee01c406340fd8116457409484aa81c703f407141459cca12aa09cc3111c3d038e01d80e2825300ec09c808b028a04a406bc04d01ad00e601c8f8e828b0294045813922664bdc0298411033a034c62b84ae8273026c052808b02720044905800f025d04e604d80a50116115c8ab85dd0ba202e44b589b88007026c00141339576002c564889d157900d60528035235204cc01d8128826714c482c83650ba202e421b8015230d00d6024803481fb00ec09c82af06223f0a071c0e302663f2a01ac803022614c41b28035033202e201ac0a50226440c864853120b217444a4808106ca05140bd89671f164b5c3bf830b03de03f404684ab00ce4bbc14c81471a86336c76b8d9f1b4617dc01a4147828e337c1888cd6828f0aa418a8d84828b02940899103219214c482c85d10a7e020401d8f8b0f16050e53780668247349c0bd82c91e4101d6091807506520aa475c40ab8156019a094c1450252050c1718e1e828b3f2c7de82ff1c31050e16b81288273038c7d282d71f6904ce15d8fbc8263455c37b412f895e019c02984370baa17444b184e2825b1e0c05941299f860aa47094125824a3f0c7d283291c25049609282bb05fe382a092ce1f057e3ed2091cdd11b9e0c446e94111815a142207ac11101e9035e64280c68027004c06b80130246381c1578e0e8247004c17183151f39046601481c9050100e66748038822f38b406784ae8223045c14e8110822f045c16281c31f3d045e7d482b71f71044607a82fb06463e6a087c25301220952086ce491eba047c6fd40f581ea3e9c7ce82d71f6103d607a8fb705763f1207ac2af06223efa004c0f5001101a6034800882130da40044101824a002201bc0370011006e00d800880cf019c00440ed82460022074c2f30011039e0b3800881cb040400440e3924a002206ec9810011036652b800881ab249c00440d38d9e0022063ce8300110316673800881872fc400440bd950a002205cd335001102ce8bf8008815b167400440a78abe0022052c56d0011027e2b580088137159c00440958aca0022046c59f0011022e2b8800881131fdc004406d83560022035c7ef001101963f1800880c71714004405f8b82002202dc5bf0011015e2f684ae80ab087c02e404f81d607fc15482ad1ea9012e09680d0809306d400440458d4e00fe302860d0f1d0086004803f12ae008400f81ab0032037c0ce8143008a2c0458190e516220b9c084404583ba00242ce84ab2246048c10e403f8012255c010801f036a06ac5088019007e52845b4891716e900fe5808b0305422c1201dc5c300110086010819c806718142ff402184be0f941e089a50042541480384268043008406c8057095500861e080df04be47cc7fe401f836e002200bc07700e60212004c01f002e073c00483850116008400c87b90ffa00be7be82731ee50086045803f0d5200241c281bf03da0eac13b83cd07f622447e892470031007e00f802100660b0c01d802f047608fc3ba8fce804300cc161803b005e08ec120823f077a19b40d78021060100ce017803b040608fc01980631e7e005c01f8009070a06fc13b826503d2038c13a4033805e00ec10486370cca03e411d823f007e00240ae83c101a6263414883991a7e2a2c0198f8b1a5100ce0048118805f022c01781ad0092) (ReplayFast.packedGroup 6 0x1e0c3ba866d0cb600942448495085a00ac03d809f027a00040ed8e9b006e00140bb871d28860324221805a8057196c33180f90056007401a402b8cda05ec0128495091203f43ba87830006461c0bc807f013a00b406081870306037c90780f30056468a012c66d00b2018401280690106349a02cc65b0cc603e400180590956454438e4059889a01cc00940258cc6196c07c806300d2020425584a900ce04f427185e3018601640124035811a00d2024c049012d01d6024808a808301d4020405b821a0102016c02d0081011602d804480f7023403d40fd811a0422079c0f3008103de02d81f881eb0c7c02040ed811a045200dc049003503ae024828681d3016c16e40e7811a03a2072c2d90081030606080408193032402040e3811a535206cc05b0631035604691a6819f023417640c580923482061c05b13dd02fe04687c68173012461640b580922842056c0490bc902a6046922e814b01240d0409f811a42d204ec0b50081024e02d900a80bb012404692ee80b3016c96f405180923be2027c0491eb5010e046909c80730484020402780b61a9a00fc05b0da9005e08f8040801b016c028400780b6014400f8b05000e0064020801f18a22d1a003c01f001a0064020808d000e0c7c00080bd12722c7404c802700710036024801f0032003450894a116d2007c00c800d013a018c05e8939002e00e65c1805d16660bc45bd4017811a016c00180b300c6007c04980170e621d848f080e1098221e421381830862040200bc00107ca2c741b68de5052a009c091896705920ccc063400d813a018c00f800d0086161426b84df009e023400185470f9602a422880170e3a0ecc255810500b213d476b803916b1013e00187310a6a0e1c8f04043811a000c2a2873123c203840218cf2801b05643a8909b0d5221344a893250e62003402784df1846137c04f404fa9ea02e2006c17502da1c74027801f001e0034023c185014900360c48391001a011a052c08d155a062204ec01f008e026606f8098809b012402690a68083010404e40a380b6315c8718084804b033c545804b00490286224871c813b027402480a50002009c559409d814a003c742800b00922b0c04e808d001e0bb4051409d8092000c059806b01420fcc06c809d02650296024805b014a01b400580a3033a4d9c0108d2101cd028e02480a301410296024806d0142002c05280ad0147028c55840ad8092037c11a8ab1009e248a054c08d044a02cc1de82350152294c05684df0f8e04ec6798aab184502b6046871d0666494a054c05b046a060c0a5836f095612bc19990e324e10296005806d01520292055c42b095102a602d804901422b1c1e780bd112231ec49c80a901562fec9b3867d01ce03841ae86af15ca269c57340ab80922ad2054c049158602841e780bd112231eca508ab50092000406f8021201e0c6c56b40a580922ac2051c0bd09de2ad2050c049003e2af204fc00f229d027602d80490186027c5fd8ac715922adc00583ab0139027e031805b00922b1c5648ab7156a0f2c12c8685051e494467c88930b1a02ec1528ac1270a2ae204ec9690b3601b45584099a01e008204aca21095500e60e58038801b0db40064091812a2eda044c00319c9021624c80f4807f000c01f4083813e09ea03ec00322d101be001878e80c702340034061809206841e9405f809201dc643404780022c72021c095101900c600b8445000602140594017808601240238031000603bc0548375002e284407a804d014601cc05f40178092011c018800301de03d402680a3002e02ca018c04900be1794018405f8006011c01d405d97061a14599405380a623d202ac09d01320092027c3db01d9012e3cf84e100cd00de03c80c6806b545c0bc403180ee0512017c0e301e900ae0778013043e38b40184015805e017c2c388a51ab500460568bb7089a03e43fa4001843e023401a802b006e012c00080110892015401a802b000201f405c801108920054027845300661144218812e80ab10dc052803a809f183c3284015811a1754397843680030124015821f011a00d402580150856111c021803300ce01742708029027a121c00080371e2a102c027842d088a0c748fa8055143a0bdc7fd8a8b020615ec974876d06ce015c09980510512047436f8df680bb02340158035043e012c00a842d090e000401b8f1500aa097445440579eaa0ba47af404f805600d410f808d0096005424380370002013c34f805c809f087c04680350056012c00a8001006e10b4223842b009e427401980670e060b34012811723e9013e0d183f10de5012e0629114802b003c0158035011a012c05285270029012e10f8035005600dc01dc0e501d500de03b91c0805700d410f84ab00de00ac021803b01a100ae10f8383095200d402180010c6a1bb402392c9091e00aa01ac21f018e034c01b84a9095600d45f7812700d100de021803b018e087c01b812b009a53c201bc0d3018e010c000821f01de1bac30486310cde03e406a8783085a00dc37386d5005619e49b28a2c806b031c25581270225000610f80f70c86012c0198049000100ce07c842b001d0006025821f01ee42dc8ba864300ce0004215842d0066018427082b48067087c07b90b7006605bc10f80f70002111418e90b70122190c01980470106012c8e08035085a))) (q (ReplayFast.packedGroup 5 0x4e05a83770026030c00d801701b6129c075401780ae06245008d35002e42dc2559123084e122c0ff401b80ae060c05c809d140212dc00b81fe80270f0406f819d0042017c062809c8017001400180b300621de4000800900d608d41b9934d01d610ac00e8a5318ba052c00580c3089202c2005c4e3006e2852000c00900060014059806b00ca004c00d80010ef200c49ae800b046a0dcc07584af003b0ef40c180df1c5a02a4183400b87e602d407d86a9095e037c0bf84f30015006e00180b300ca006c1a087790eda0b3405084ae8037178c2ee801f095e112402580db0765004e0018005016601ac03283f306a600042ea85e301da02d49b384af030e060ca00817f00260056021806e80271cc40e380f1154900069b380090156000c1f98447000200a4254848b085a12bc0668011016a492c02e810f0d522c5457d80e5162d0026001800501660fcc0778085002600c403e8009013e151c3b0874f03b600540c180cd094e01541bf8141060a081200ac003010a10ac2a388cf01aa12ba009c003000a02cc0428429198601ac03283f3016a004c398876d0ec2006c00e82b90082009400a80990196031200ac085004e302c91f84af01460052013c15721b2031409b824d2646012c3204025800602cc035819d14a605fc0788018803b000c0778cc306c6031a00dc731010a10a466180ef00360074038923f26a2019a00dc0cd01be0fcc05a895d02fe00aa009c0b5000602ba007c003000e003400280b307e61da400780130a8e02bc05a40138cda1224255800301661dd43c1806b0306037c9d48305003205fca7b8891000202f457d400f800e0034002800307e602cc035876901ea006c8ce80130c8e006426f80f5001e033c228871d095e011c529867d02fe1b949de94f68037015c05a4013807a151c05a4005800a003c00d80250006004c017804d01dd004e009804900ea08dc039915d0955004e001802500c6003c00980cf01a6031c62b807900a612ba012c00f004a02dc6934025801e006e09e8066800b000c07e80e7000a006c0418135027a067401280d101de10ac01a817b006e071c0138044806f1e840334027804e00da022c14300dd00de3bc808f005218ec07d40358006501a012c01b026a067409e8083000a029401280ad088a039c06e83f3016a05ec1b68067005b000c3d08269095205fc0228731005703c4005402580060214215802502f60db403387a114de071c03740258c2a019a00dc003000a0094073817902ee1c743a9802b088a330c04285831d0a0144215808906da038c00d8a528057034407780910a6e00cc033402580e6029a002c0fd0006) (q (ReplayFast.packedGroup 3 0x212002c00100060014056803a800b035c07740018012000400580050892004c00880230916000ca0384470066019c271923f00290046253842b085a122c0098003016601ac1f980110bce02d4071806f0e6218cc019809b00490016001800501660024005800100d601941f980d100ee12ac0c180db01be033438e915f018603a405f80b5005a019c09f80170ebe4c8c02780d8802f02ec0438003016601ac032803f012603dc02e80e11bca00e400b8834801700240058013885246ac04189cb0955002e005835306f222441f98005000602cc01880b50eda1de4000800900d6004c04480179fa200648ed80bd1605) (ReplayFast.packedGroup 0 0xda000c0068007001e000400280d1012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37948 : (runProg 6 (evenMask 217) (s37948,get4 s37948 0) p37948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z4298,Z962,Z962⟩,⟨(R u80 Z1638 80),Z5368,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3581,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z4656,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,Z5668,Z1838,Z1838⟩,⟨Z2743,Z7206,Z2743,Z2743⟩⟩,⟨⟨Z334,Z3783,Z334,Z334⟩,⟨Z1355,(R (R Z4924 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2177,Z6192,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4062 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6541,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3095 124),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z4364,Z991,Z991⟩,⟨(R Z1733 u38 38),Z5426,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2578 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3633,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1169 u24 24),Z4696,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u104 104),Z5741,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u102 Z2777 102),Z7311,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3830,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,(R (R Z4945 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,⟨(R u124 Z2985 124),Z7582,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4080 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1497 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z6616 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7738,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3428,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z4452,Z1025,Z1025⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3689,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u29 Z1255 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5853,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7371 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z455 u77 77),Z3877,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1403,(R (R Z4965 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨(R Z3023 u60 60),(R (R Z7643 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4107 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5234,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u80 Z2471 80),(R (R Z6719 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3235 u64 64),(R Z7781 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u124 Z2665 124),Z7088,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1327,Z4798,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z3992,Z531,Z531⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4986 u12 12) u76 76),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2270,(R (R Z6480 u24 24) u88 88),Z2270,Z2270⟩,⟨(R u124 Z3079 124),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z925,Z4231,Z925,Z925⟩,⟨(R u93 Z1582 93),Z5306,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,Z4315,Z970,Z970⟩,⟨(R u80 Z1648 80),Z5376,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z160,Z3594,Z160,Z160⟩,⟨Z1139,Z4668,Z1139,Z1139⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨(R Z2757 u38 38),(R (R Z7233 u24 24) u88 88),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u103 Z341 103),Z3795,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1359,(R (R Z4930 u12 12) u76 76),Z1359,Z1359⟩,⟨(R Z2184 u110 110),Z6216,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2942,(R Z7556 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z4066 u12 12) u76 76),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1476 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z6565 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3099 124),(R Z7706 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4380,Z998,Z998⟩,⟨(R u102 Z1749 102),Z5441,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2589 49),Z6946,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3641,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1187,Z4716,Z1187,Z1187⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5748,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2787,(R (R Z7334 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z381 80),Z3849,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1384,(R (R Z4950 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2219,(R (R Z6356 u24 24) u88 88),Z2219,Z2219⟩,⟨Z2989,Z7612,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3182 u64 64),(R Z7742 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,Z4467,Z1035,Z1035⟩,⟨(R u103 Z1798 103),Z5531,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2647,(R (R Z6979 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z277 102),Z3694,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1292 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z5865,Z2049,Z2049⟩,⟨Z2828,Z7491,Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),Z3881,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1408,(R (R Z4969 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2240,Z6444,Z2240,Z2240⟩,⟨(R u124 Z3030 124),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4116 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z6755,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3244,(R (R Z7802 u64 64) u104 104),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),Z4551,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5613,Z1826,Z1826⟩,⟨(R u124 Z2672 124),(R (R Z7095 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨Z1335,Z4844,Z1335,Z1335⟩,⟨Z2150,Z6060,Z2150,Z2150⟩,⟨Z2868,Z7513,Z2868,Z2868⟩⟩,⟨⟨Z550,Z4023,Z550,Z550⟩,⟨Z1444,(R (R Z4991 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u124 Z2276 124),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3083 124),(R (R Z7671 u24 24) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z930,Z4247,Z930,Z930⟩,⟨(R u93 Z1592 93),Z5322,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z4327,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5381,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6850,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3614,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1144 u88 88),Z4678,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R u102 Z2768 102),(R Z7249 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u103 Z345 103),Z3811,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1367,(R (R Z4935 u12 12) u76 76),Z1367,Z1367⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z2965,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4070 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3103 124),(R Z7717 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z4416,Z1005,Z1005⟩,⟨(R u102 Z1755 102),Z5459,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2602 113),Z6952,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1193,(R (R Z4734 u12 12) u76 76),Z1193,Z1193⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5784,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2802,(R (R Z7338 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨Z1391,(R (R Z4954 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2224,Z6388,Z2224,Z2224⟩,⟨Z2999,(R (R Z7634 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4096 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),Z5198,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6649 u64 64),Z2435,Z2435⟩,⟨Z3206,Z7748,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z4496,Z1039,Z1039⟩,⟨(R u103 Z1809 103),Z5572,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2652 u60 60),Z7039,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u102 Z286 102),Z3716,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1307,Z4782,Z1307,Z1307⟩,⟨(R (R Z2054 u38 38) u39 39),Z5942,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7501 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 Z502 78),Z3885,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1412,(R (R Z4975 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2244,(R (R Z6452 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u124 Z3034 124),(R (R Z7658 u24 24) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z902,Z4190,Z902,Z902⟩,⟨(R u29 Z1564 29),Z5292,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6771 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z4568,Z1102,Z1102⟩,⟨Z1830,Z5638,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R Z7111 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3761,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1343,Z4887,Z1343,Z1343⟩,⟨Z2157,Z6096,Z2157,Z2157⟩,⟨(R Z2888 u88 88),Z7524,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,⟨(R u124 Z1452 124),(R (R Z4997 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2285 124),Z6508,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3087 124),(R (R Z7676 u24 24) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z934,Z4254,Z934,Z934⟩,⟨Z1604,Z5342,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4347,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R (R Z6862 u64 64) u104 104),Z2574,Z2574⟩⟩,⟨⟨Z177,Z3618,Z177,Z177⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R Z1865 u104 104),Z5734,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,(R Z7269 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z354,Z3824,Z354,Z354⟩,⟨Z1374,(R (R Z4939 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨(R u124 Z2976 124),(R (R Z7574 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4075 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z6597 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7723,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z4446,Z1018,Z1018⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3663,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1198 u88 88),(R (R Z4738 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2023 103),Z5846,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2817,(R Z7354 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z4960 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2231,(R (R Z6401 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3017,(R (R Z7638 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5220,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6680,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R Z7770 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨Z2660,(R (R Z7056 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z290 78),Z3725,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1317,Z4788,Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z5996,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,(R (R Z7505 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z512,(R (R Z3976 u12 12) u76 76),Z512,Z512⟩,⟨Z1418,(R (R Z4980 u12 12) u76 76),Z1418,Z1418⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6468 u24 24) u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3042,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z921,Z4206,Z921,Z921⟩,⟨(R u29 Z1568 29),Z5301,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),Z4588,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,Z3765,Z329,Z329⟩,⟨Z1349,Z4903,Z1349,Z1349⟩,⟨Z2170,Z6172,Z2170,Z2170⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7530 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4054 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R Z6532 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3091 124),(R (R Z7680 u24 24) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z957,Z4288,Z957,Z957⟩,⟨(R (R Z1629 u16 16) u64 64),Z5353,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z4306,Z967,Z967⟩,⟨Z1639,Z5369,Z1639,Z1639⟩,⟨Z2548,Z6839,Z2548,Z2548⟩⟩,⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,Z4658,Z1127,Z1127⟩,⟨Z1840,Z5670,Z1840,Z1840⟩,⟨Z2745,Z7209,Z2745,Z2745⟩⟩,⟨⟨(R u103 Z335 103),Z3787,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1356,(R (R Z4925 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2178,Z6200,Z2178,Z2178⟩,⟨(R u113 Z2933 113),Z7550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4063 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3096 124),Z7688,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z4367,Z992,Z992⟩,⟨(R Z1734 u38 38),Z5433,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2579 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3635,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1170 u24 24),Z4706,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u104 104),Z5743,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u102 Z2779 102),Z7314,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3842,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1381,(R (R Z4946 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2211,(R Z6291 u64 64),Z2211,Z2211⟩,⟨(R u124 Z2986 124),(R Z7587 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4081 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5046 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2412 109),(R Z6620 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z4454,Z1029,Z1029⟩,⟨(R Z1791 u39 39),Z5521,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3690,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R u93 Z1281 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5858,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2822,(R Z7375 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨Z1404,(R (R Z4966 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2237,(R Z6420 u104 104),Z2237,Z2237⟩,⟨(R u124 Z3026 124),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4108 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5237,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2480 80),(R (R Z6736 u24 24) u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3237,(R Z7786 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4539,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨(R u124 Z2668 124),Z7089,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨Z1328,Z4814,Z1328,Z1328⟩,⟨Z2133,Z6036,Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7510 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),Z3995,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1440,(R (R Z4987 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u124 Z2271 124),(R (R Z6484 u24 24) u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3080 124),(R (R Z7667 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z926,Z4232,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5308,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z4316,Z971,Z971⟩,⟨(R u80 Z1651 80),Z5377,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3595,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1140,Z4671,Z1140,Z1140⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨Z2762,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z342 103),Z3797,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1360,(R (R Z4931 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2185 u110 110),Z6224,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2946,Z7562,Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4067 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1477 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z6568 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3100 124),(R Z7707 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4399,Z999,Z999⟩,⟨(R u102 Z1750 102),Z5448,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2590 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3642,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1190,Z4719,Z1190,Z1190⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5770,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2789,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2789,Z2789⟩⟩,⟨⟨(R u80 Z384 80),Z3854,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1385,(R (R Z4951 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2220,Z6360,Z2220,Z2220⟩,⟨Z2990,(R Z7617 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4093 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6632,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3183,(R Z7745 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z4474,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R Z2649 u60 60),(R (R Z6980 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 Z281 78),Z3708,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1293 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨(R u103 Z2829 103),Z7494,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u78 Z491 78),Z3882,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1409,(R (R Z4972 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3031 124),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z883,(R (R Z4118 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1555 29),Z5257,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6756 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3245,(R (R Z7807 u64 64) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,Z4552,Z1091,Z1091⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨Z2673,(R (R Z7107 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z314,Z3758,Z314,Z314⟩,⟨Z1337,Z4852,Z1337,Z1337⟩,⟨Z2151,(R Z6072 u104 104),Z2151,Z2151⟩,⟨Z2871,Z7516,Z2871,Z2871⟩⟩,⟨⟨Z551,Z4027,Z551,Z551⟩,⟨(R u124 Z1446 124),(R (R Z4992 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2279,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2279,Z2279⟩,⟨(R u124 Z3084 124),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z931,Z4248,Z931,Z931⟩,⟨(R u93 Z1593 93),Z5335,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z4328,Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5398,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3615,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1145 u88 88),Z4679,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,Z5716,Z1859,Z1859⟩,⟨(R u102 Z2770 102),Z7251,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R (R Z4936 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨(R Z2970 u60 60),(R (R Z7571 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4071 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6584,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3104 124),Z7718,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,Z4420,Z1009,Z1009⟩,⟨(R u102 Z1756 102),Z5489,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2603 113),Z6953,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z4735 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2020 103),Z5788,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),(R (R Z7340 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,(R (R Z4955 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2225,Z6392,Z2225,Z2225⟩,⟨Z3011,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4098 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1527 93),Z5203,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2446,(R Z6652 u64 64),Z2446,Z2446⟩,⟨(R Z3207 u110 110),(R Z7753 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z4498,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1810 103),Z5575,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2653 u60 60),(R (R Z7041 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u78 Z287 78),Z3718,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1309,Z4783,Z1309,Z1309⟩,⟨(R Z2055 u39 39),Z5975,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2833 103),(R (R Z7502 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u78 Z503 78),Z3886,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,(R (R Z4977 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2247,(R (R Z6456 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u124 Z3035 124),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z906,Z4196,Z906,Z906⟩,⟨(R u29 Z1565 29),Z5293,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6773,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,Z4575,Z1105,Z1105⟩,⟨Z1831,Z5643,Z1831,Z1831⟩,⟨(R u49 Z2693 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3762,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1344,Z4888,Z1344,Z1344⟩,⟨Z2158,Z6116,Z2158,Z2158⟩,⟨(R (R Z2889 u88 88) u104 104),Z7525,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,⟨(R u124 Z1454 124),(R (R Z4998 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2290 u76 76),Z6516,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3088 124),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z936,Z4262,Z936,Z936⟩,⟨Z1606,Z5347,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z4350,Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6863,Z2575,Z2575⟩⟩,⟨⟨Z179,Z3619,Z179,Z179⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨(R Z1866 u104 104),Z5736,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u102 Z2774 102),Z7307,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z357,Z3826,Z357,Z357⟩,⟨Z1375,(R (R Z4940 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2199,(R Z6264 u104 104),Z2199,Z2199⟩,⟨Z2979,(R (R Z7575 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4077 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z6600 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7733 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z4449,Z1019,Z1019⟩,⟨(R Z1786 u39 39),Z5501,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R Z1199 u88 88),(R (R Z4739 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5848,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2818,Z7356,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z4961 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2232,(R (R Z6404 u24 24) u88 88),Z2232,Z2232⟩,⟨Z3018,(R (R Z7640 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4104 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5225,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6692,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7774 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨(R u29 Z1050 29),Z4531,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨(R u124 Z2662 124),Z7082,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3726,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1321,Z4789,Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z6000 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R (R Z7506 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z524,Z3983,Z524,Z524⟩,⟨Z1424,(R (R Z4981 u12 12) u76 76),Z1424,Z1424⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6472 u24 24) u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3043,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3043,Z3043⟩⟩,⟨⟨Z922,Z4211,Z922,Z922⟩,⟨(R u29 Z1569 29),Z5302,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),Z4651,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1835,Z5658,Z1835,Z1835⟩,⟨(R Z2731 u101 101),(R Z7127 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z330 103),Z3767,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1350,(R (R Z4921 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2171,Z6180,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z7532,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4055 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z6533,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3092 124),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z958,Z4290,Z958,Z958⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5357,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z4310,Z968,Z968⟩,⟨(R u80 Z1642 80),Z5371,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R Z6840 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z1128,Z4660,Z1128,Z1128⟩,⟨Z1844,Z5671,Z1844,Z1844⟩,⟨Z2749,Z7213,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z336 103),Z3793,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1357,(R (R Z4926 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2182,(R Z6204 u104 104),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R Z7551 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4064 u12 12) u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3097 124),(R Z7689 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z4368,Z993,Z993⟩,⟨(R Z1735 u38 38),Z5436,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2586 49),Z6918,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z190,Z3637,Z190,Z190⟩,⟨(R Z1172 u24 24),Z4707,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5745,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2780 102),(R (R Z7320 u24 24) u88 88),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3843,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1382,(R (R Z4947 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2212,(R (R Z6353 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u124 Z2987 124),Z7588,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4082 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1500,(R (R Z5047 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3180 u64 64),(R Z7740 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z61,Z3460,Z61,Z61⟩,⟨Z1030,Z4456,Z1030,Z1030⟩,⟨(R u103 Z1796 103),Z5526,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,(R (R Z6977 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z275 78),Z3691,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u93 Z1286 93),(R (R Z4746 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5862,Z2047,Z2047⟩,⟨(R u103 Z2823 103),(R (R Z7489 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z469,Z3879,Z469,Z469⟩,⟨Z1406,(R (R Z4967 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨(R u124 Z3028 124),(R (R Z7645 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4114 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5242,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z6752 u24 24) u88 88),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3242,(R Z7797 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4547,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u124 Z2669 124),Z7091,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z305,Z3739,Z305,Z305⟩,⟨Z1329,Z4819,Z1329,Z1329⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4007,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1441,(R (R Z4989 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2273,(R (R Z6488 u24 24) u88 88),Z2273,Z2273⟩,⟨(R u124 Z3081 124),(R (R Z7668 u24 24) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z927,Z4234,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5312,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,Z4318,Z972,Z972⟩,⟨(R Z1654 u88 88),Z5378,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z6848 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z164,Z3596,Z164,Z164⟩,⟨(R Z1142 u88 88),Z4674,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,Z5698,Z1853,Z1853⟩,⟨(R u102 Z2763 102),(R Z7240 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1362,(R (R Z4932 u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2187 u110 110),Z6228,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2953,(R (R Z7567 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z741,(R (R Z4068 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1483 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R Z6572 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3101 124),(R Z7708 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z4404,Z1003,Z1003⟩,⟨(R u102 Z1751 102),Z5449,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2591 49),Z6949,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨Z1191,Z4730,Z1191,Z1191⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5774,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2792,(R (R Z7336 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u80 Z390 80),Z3855,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1386,(R (R Z4952 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2222,Z6368,Z2222,Z2222⟩,⟨Z2991,(R Z7622 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4094 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1505 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6644,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3195,(R Z7746 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z4476,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1800,Z5567,Z1800,Z1800⟩,⟨(R Z2650 u60 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3710,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u93 Z1299 93),Z4771,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z5906 u24 24) u88 88),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u103 Z2830 103),Z7495,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u78 Z492 78),Z3883,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,(R (R Z4973 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2242,(R (R Z6449 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u124 Z3032 124),(R (R Z7653 u24 24) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z894,(R (R Z4119 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z6758,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3246,(R Z7832 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z4563,Z1095,Z1095⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u124 Z2674 124),(R (R Z7109 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨Z1341,Z4857,Z1341,Z1341⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨Z2877,(R Z7521 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z554,Z4028,Z554,Z554⟩,⟨(R u124 Z1448 124),(R (R Z4995 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2280 124),Z6500,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3085 124),(R (R Z7673 u24 24) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z932,Z4251,Z932,Z932⟩,⟨(R u93 Z1594 93),Z5340,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z4343,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5401,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6856 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z173,Z3616,Z173,Z173⟩,⟨Z1146,Z4680,Z1146,Z1146⟩,⟨Z1860,Z5732,Z1860,Z1860⟩,⟨Z2771,(R Z7257 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z347,Z3821,Z347,Z347⟩,⟨Z1369,(R (R Z4937 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2196,(R (R Z6248 u24 24) u88 88),Z2196,Z2196⟩,⟨(R u124 Z2973 124),(R (R Z7572 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4073 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3105,Z7719,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),Z4422,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u102 Z1757 102),Z5494,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2604 113),Z6955,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z4736 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),Z5841,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,(R (R Z7341 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z4956 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨Z3012,(R (R Z7636 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4099 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 Z1528 93),Z5212,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z6656,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3208 u110 110),(R Z7758 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z4500,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1811,Z5577,Z1811,Z1811⟩,⟨(R Z2654 u60 60),(R Z7052 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3719,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1311,Z4785,Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R (R Z7503 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z3974 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1414,(R (R Z4978 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2253,(R (R Z6460 u24 24) u88 88),Z2253,Z2253⟩,⟨Z3038,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z907,Z4199,Z907,Z907⟩,⟨(R u29 Z1566 29),Z5296,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z4576,Z1114,Z1114⟩,⟨Z1832,Z5645,Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3763,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1347,Z4897,Z1347,Z1347⟩,⟨Z2159,(R (R Z6124 u24 24) u88 88),Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),Z7528,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z558,Z4047,Z558,Z558⟩,⟨(R u124 Z1457 124),(R (R Z5000 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),(R (R Z7678 u24 24) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z941,Z4266,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),Z5350,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4352,Z988,Z988⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6868 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,Z3620,Z183,Z183⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨(R Z1867 u104 104),Z5738,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2775,(R (R Z7308 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z360,Z3827,Z360,Z360⟩,⟨Z1376,(R (R Z4941 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2205,Z6276,Z2205,Z2205⟩,⟨(R u124 Z2983 124),(R (R Z7576 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4078 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6604 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7734,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z4450,Z1023,Z1023⟩,⟨(R Z1787 u39 39),Z5502,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z259,Z3668,Z259,Z259⟩,⟨Z1200,(R (R Z4740 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5849,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7362 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z4962 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2233,Z6408,Z2233,Z2233⟩,⟨(R Z3020 u60 60),(R (R Z7641 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4105 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5229,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6704,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R (R Z7775 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1057 29),Z4534,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,Z5592,Z1820,Z1820⟩,⟨(R u124 Z2663 124),(R (R Z7083 u24 24) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u102 Z292 102),Z3729,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1322,Z4793,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6004,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z7507 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z525,Z3986,Z525,Z525⟩,⟨(R Z1435 u60 60),(R (R Z4984 u12 12) u76 76),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6473 u24 24) u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3044,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z923,Z4216,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5303,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),Z4654,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2734,(R Z7157 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z332,Z3769,Z332,Z332⟩,⟨Z1353,(R (R Z4922 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2172,Z6184,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z7533,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4058 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),Z6536,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3093 124),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z959,Z4294,Z959,Z959⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5358,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z4314,Z969,Z969⟩,⟨(R u80 Z1644 80),Z5375,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1131,Z4667,Z1131,Z1131⟩,⟨Z1846,Z5688,Z1846,Z1846⟩,⟨Z2752,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2752,Z2752⟩⟩,⟨⟨Z340,Z3794,Z340,Z340⟩,⟨Z1358,(R (R Z4927 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2183 u110 110),Z6208,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2939 113),Z7554,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4065 u12 12) u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1475 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),Z6564,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110)⟩,⟨(R u124 Z3098 124),(R Z7697 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z4374,Z997,Z997⟩,⟨Z1736,Z5438,Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3639,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨(R u102 Z1969 102),Z5746,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2782,(R (R Z7332 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨Z1383,(R (R Z4948 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2217,(R (R Z6355 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u124 Z2988 124),(R Z7589 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R (R Z6625 u64 64) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),(R Z7741 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z4462,Z1031,Z1031⟩,⟨(R u103 Z1797 103),Z5527,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z6978 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z276,Z3692,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z4747 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z5864,Z2048,Z2048⟩,⟨(R u103 Z2827 103),Z7490,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z479,Z3880,Z479,Z479⟩,⟨Z1407,(R (R Z4968 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2239,Z6440,Z2239,Z2239⟩,⟨(R u124 Z3029 124),(R (R Z7646 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4115 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6754,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3243,(R Z7801 u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4548,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u124 Z2671 124),(R Z7094 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z306,Z3741,Z306,Z306⟩,⟨Z1330,Z4824,Z1330,Z1330⟩,⟨Z2139,(R (R Z6056 u24 24) u88 88),Z2139,Z2139⟩,⟨Z2867,Z7512,Z2867,Z2867⟩⟩,⟨⟨Z538,Z4012,Z538,Z538⟩,⟨(R u124 Z1443 124),(R (R Z4990 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3082 124),(R (R Z7670 u24 24) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z929,Z4236,Z929,Z929⟩,⟨(R u93 Z1591 93),Z5316,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3329,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z4322,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5380,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6849,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3613,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u88 88),Z4675,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨Z2764,Z7248,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z344 103),Z3800,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1364,(R (R Z4933 u12 12) u76 76),Z1364,Z1364⟩,⟨(R Z2188 u110 110),(R Z6232 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2964,(R (R Z7569 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4069 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6576,Z2382,Z2382⟩,⟨(R u124 Z3102 124),(R Z7709 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z1004,Z4407,Z1004,Z1004⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨Z2600,Z6950,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z4732,Z1192,Z1192⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z5782,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2796,(R (R Z7337 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3856,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R (R Z4953 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2223,Z6376,Z2223,Z2223⟩,⟨Z2997,(R (R Z7633 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4095 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1507 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z6648,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3205 u110 110),(R (R Z7747 u64 64) u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z4494,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1808 103),Z5570,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,(R Z7021 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z283 102),Z3715,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1304,Z4777,Z1304,Z1304⟩,⟨(R (R Z2052 u38 38) u39 39),Z5938,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2831,(R Z7500 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨Z1411,(R (R Z4974 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2243,(R (R Z6451 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u124 Z3033 124),(R (R Z7654 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z896,(R (R Z4120 u12 12) u76 76),Z896,Z896⟩,⟨(R u29 Z1557 29),Z5266,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6769,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,Z4564,Z1101,Z1101⟩,⟨Z1829,Z5633,Z1829,Z1829⟩,⟨Z2677,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z321,Z3760,Z321,Z321⟩,⟨Z1342,Z4861,Z1342,Z1342⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,⟨(R Z2887 u104 104),Z7522,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z555,Z4035,Z555,Z555⟩,⟨Z1450,(R (R Z4996 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u124 Z2282 124),(R Z6504 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3086 124),(R (R Z7674 u24 24) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z933,Z4252,Z933,Z933⟩,⟨(R u93 Z1595 93),Z5341,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R (R Z6820 u24 24) u88 88),Z2522,Z2522⟩,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z4346,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5403,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6857 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3617,Z174,Z174⟩,⟨(R Z1147 u88 88),Z4686,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z5733,Z1864,Z1864⟩,⟨(R u102 Z2772 102),(R Z7266 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1370,(R (R Z4938 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2197,Z6252,Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R (R Z7573 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z750,(R (R Z4074 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1489 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7722 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z4444,Z1017,Z1017⟩,⟨Z1762,Z5498,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6957,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R (R Z4737 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),Z5843,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z4959 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨Z3016,(R (R Z7637 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5217,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3209 u110 110),(R Z7769 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4516,Z1042,Z1042⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨(R u124 Z2659 124),Z7054,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u102 Z289 102),Z3724,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1316,Z4787,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5992,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3975 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1415,(R (R Z4979 u12 12) u76 76),Z1415,Z1415⟩,⟨(R Z2263 u60 60),(R (R (R Z6464 u24 24) u88 88) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3041,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z920,Z4200,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5299,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z4584,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z5646,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3764,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1348,Z4899,Z1348,Z1348⟩,⟨Z2164,(R Z6140 u104 104),Z2164,Z2164⟩,⟨(R (R Z2891 u88 88) u104 104),Z7529,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u76 76),Z4048,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1460 u76 76),(R (R Z5001 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2300 45),Z6528,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3090 124),(R (R Z7679 u24 24) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z943,Z4270,Z943,Z943⟩,⟨(R (R Z1628 u24 24) u64 64),Z5351,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z4354,Z989,Z989⟩,⟨Z1732,Z5417,Z1732,Z1732⟩,⟨(R u49 Z2577 49),(R Z6873 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z186,Z3632,Z186,Z186⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z1868,Z5739,Z1868,Z1868⟩,⟨(R u102 Z2776 102),Z7310,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1378,(R (R Z4942 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨(R u124 Z2984 124),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4079 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1495 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6608 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7735,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,Z4451,Z1024,Z1024⟩,⟨(R Z1788 u39 39),Z5511,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3670,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1254,(R (R Z4741 u12 12) u76 76),Z1254,Z1254⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5852,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2820,(R Z7370 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z4964 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨(R Z3021 u60 60),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4106 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),(R Z6708 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3234 u64 64),Z7776,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨Z2664,Z7085,Z2664,Z2664⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3732,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1323,Z4795,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,(R (R Z7508 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z530,Z3991,Z530,Z530⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4985 u12 12) u76 76),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2269,(R (R Z6476 u24 24) u88 88),Z2269,Z2269⟩,⟨Z3051,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z924,Z4227,Z924,Z924⟩,⟨(R u93 Z1581 93),Z5305,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z4655,Z1120,Z1120⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨Z2736,(R (R Z7203 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u103 Z333 103),Z3773,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1354,(R (R Z4923 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2176,(R (R Z6188 u24 24) u88 88),Z2176,Z2176⟩,⟨(R u113 Z2927 113),Z7536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4059 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),(R Z6540 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3094 124),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z960,Z4296,Z960,Z960⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5363,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6833,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37948 ok37948)
