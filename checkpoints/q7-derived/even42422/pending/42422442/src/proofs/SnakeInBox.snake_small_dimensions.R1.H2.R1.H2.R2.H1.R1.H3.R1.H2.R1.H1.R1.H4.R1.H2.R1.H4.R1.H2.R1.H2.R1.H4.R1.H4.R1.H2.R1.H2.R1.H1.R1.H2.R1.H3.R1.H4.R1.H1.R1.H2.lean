import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s24257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 999886538786652302) (lf 918839888374759464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499755) (lf 6494001586253917896712) (lf 499755) (lf 499755)) (node (lf 15101313244) (lf 8781587024572645507120) (lf 15101313244) (lf 15101313244))) (node (node (lf 92919001325703) (lf 138549068849182) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 1008922876843819060) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 6789194529629104635916) (lf 46734412128261) (lf 46734412128261)) (lf 1049465172316979368)) (node (node (lf 5436219407) (lf 1134992878205108248) (lf 5436219407) (lf 5436219407)) (node (lf 8707709976289488437388) (lf 1062934733338279944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 1062930883167911956) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 9298262528114529304756)) (node (node (lf 118207768879239) (lf 1008916278163341340) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973625493) (lf 11812429872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 1098979471933243424) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1008901985585709100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295240175770) (lf 8707691939896383438856) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925283) (lf 8707908139066776682552) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289445) (lf 138553498976310) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 8707908114877520871436) (lf 1630279) (lf 1630279)) (lf 130307900154029)) (node (node (lf 82814444134824463330082835) (lf 1135007171856482328) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 698140415144149006) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 135249863294996) (lf 114912724033677) (lf 114912724033677)) (lf 974905)) (node (node (lf 31338296188951) (lf 6715371534432717832222) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104730989123407855638) (lf 1071965573368102982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 7305658340891777351716) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 963877532842246168) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 1008923975818592300) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 9002947931467330224136) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 8707800060372300988486) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 123157383241780) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 138551887511624) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1107963581577822222) (lf 57729259987013) (lf 57729259987013)) (lf 7449976937)) (node (node (lf 99516071190675) (lf 6641539521041959993372) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 10403102742) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929432590) (lf 9076590800270807924758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15973728446)) (node (node (lf 101165338640520) (lf 1135007172259135518) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076626847213796245654) (lf 8707493781512778776584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 134151425392676) (lf 1827027) (lf 1827027)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 123158389817372) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1008922876441165870) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 792710503452639244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 954873085252239432) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390292621) (lf 138553499222100) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 101164599672846) (lf 128106595147913) (lf 128106595147913)) (lf 16443662547)) (node (node (lf 7822230220957683957892) (lf 1135001674566696988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1044925283906158628) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 11140382752) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 85837127663780156267462668) (lf 138553498779678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 738665108095631368) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832803997) (lf 8560226090190170095654) (lf 14832803997) (lf 14832803997)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 138551351377960) (lf 18144022470681) (lf 18144022470681)) (node (lf 417835) (lf 8560036922513145774088) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 130853695766576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 783718705078321192) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 900825490804768822) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 8707655913298387664908) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235)) (node (node (lf 3288604685) (lf 6641584554839210524696) (lf 3288604685) (lf 3288604685)) (node (lf 61026184060943) (lf 85221546655756) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 8560036929110215540756) (lf 59928820162573) (lf 59928820162573)) (lf 7986667575)) (node (node (lf 100615985488007) (lf 1008918477186629660) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 1107982275759226928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 13288128544) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 1135006073687015468) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 107761266884616) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 8560181070686570725444) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 94568939372588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 123158994092108) (lf 101716705222793) (lf 101716705222793)) (node (lf 98530627489893313900199942) (lf 9076473702282449567758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127393965)) (node (node (lf 12013723795) (lf 138551351246872) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 792718756098211854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 747680004065984534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852597305)) (node (node (lf 31337759285257) (lf 1134999475677626398) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957927) (lf 15570526312) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 9002758795676143108132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408169))) (node (node (node (lf 13221666949) (lf 138551552573464) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 864791195690647598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 9003056017858387312648) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 129755660517446) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 963877534855512118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15772016811) (lf 138553499123784) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 90169483231246) (lf 57729259986953) (lf 57729259986953)) (lf 7449944145)) (node (node (lf 86321931657349) (lf 1134993977985187868) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318457409704) (lf 101165472088096) (lf 97318457409704) (lf 97318457409704)) (node (lf 663631) (lf 127553416003606) (lf 663631) (lf 663631)) (lf 3219847)) (node (node (lf 253979) (lf 123158188507166) (lf 253979) (lf 253979)) (node (lf 31339772813353) (lf 6124958618387998687240) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 6789194543922755797030) (lf 1663131) (lf 1663131)) (lf 3473717))) (node (node (node (lf 11208351879) (lf 878294296917508126) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 1008906384169156660) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115490054320) (lf 1044912086343483404) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015))) (node (node (lf 95668115988618) (lf 15033983054) (lf 95668115988618) (lf 95668115988618)) (node (lf 97318390243469) (lf 698134917183275016) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 8707800029585975410702) (lf 128107132035209) (lf 128107132035209)) (lf 2007157)) (node (node (lf 47830433718291) (lf 7527082315773431414812) (lf 47830433718291) (lf 47830433718291)) (node (lf 64324987297813) (lf 828753601303609382) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 891809487940616224) (lf 16309182611) (lf 16309182611)) (lf 3457297)) (node (node (lf 990895282651873428) (lf 774711500119310376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107875993) (lf 936823494652723208) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 135251071254566) (lf 1826911) (lf 1826911)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 1135019267558309928) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 7231916385199915925512) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 107764488110136) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 900827139132686376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716705222823) (lf 138551351492662) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907571875973) (lf 107761535320076) (lf 125907571875973) (lf 125907571875973)) (lf 16040943787)) (node (node (lf 5436088329) (lf 1135001674298261528) (lf 5436088329) (lf 5436088329)) (node (lf 91277957943850287122169870) (lf 828747552983023628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 8560117993903508357140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577781943)) (node (node (lf 7896026205551489900690) (lf 1008922875233206300) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 936856485035114564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 15570108448) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1008916279237083180) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7674737322161552801800) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 8707800059272789360708) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 138550009159724) (lf 3020136461) (lf 3020136461)) (node (lf 6789194545579406164104) (lf 123159530963028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 828740400520101902) (lf 127008023044231) (lf 127008023044231)) (lf 1135037413930401964)) (node (node (lf 29139004497941) (lf 123155503497240) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 936833944174329870) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806735) (lf 10066591766) (lf 61028331806735) (lf 61028331806735)) (lf 139104597278908)) (node (node (lf 10330428900450345582600) (lf 864786796570329118) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107859607) (lf 5239505895649074839560) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 9002803831672416895012) (lf 778315) (lf 778315)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 878296495806578716) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 123158188638254) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 7674485122781442850828) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 9003056051943247773766) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 12885540931) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1135023668020805708) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 8560036925811680657422) (lf 57729796874249) (lf 57729796874249)) (lf 893033)) (node (node (lf 117108257235077) (lf 864783497901178908) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 1269792) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 828752495148040224) (lf 123709085556937) (lf 123709085556937)) (lf 3449251)) (node (node (lf 1269907) (lf 1008918477320847390) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 78074452492296) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 9002803832771928522790) (lf 6241820701) (lf 6241820701)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 107215269904414) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 138551351476276) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 1107962482066194444) (lf 680003) (lf 680003)) (lf 860263)) (node (node (lf 2214715405) (lf 138552693514324) (lf 2214715405) (lf 2214715405)) (node (lf 103915460010125) (lf 747682759421771784) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 135249460641806) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664461525)) (node (node (lf 30238650327059) (lf 1135007172124917788) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 11141341222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879364) (lf 1062946276330831904) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3277077)) (node (node (lf 18144022421519) (lf 783718699374067752) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288604825) (lf 1098953083653980168) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321431) (lf 101166881374256) (lf 15101321431) (lf 15101321431)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1008923975550156840) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 8707655911099364409352) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 8707800052675719594040) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 123158389915688) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 123157516763190) (lf 128105521160359) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 114358605185036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742797)) (node (node (lf 10035389090458612383756) (lf 1008905282778464280) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 97318524477583) (lf 10403020812) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 8560181044298291658772) (lf 114912724082829) (lf 114912724082829)) (lf 974965)) (node (node (lf 1253401) (lf 138553498763292) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 1071964473856475204) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 1099005860212703264) (lf 135804116164759) (lf 135804116164759)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1135019267826745388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 114358336749576) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 130855037943876) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 138550143377454) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8560118009301034123400) (lf 16913268928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466154191170060422) (lf 1044913185855111182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119)) (node (node (lf 83417800140907063963435012) (lf 1135024764042788888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 1071941932995690510) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 90170020102166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577847487)) (node (node (lf 101715094446217) (lf 1008905283181117470) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 6493884492663606050824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 900827138327379996) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 1135019267960963118) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564831) (lf 8707529812508821061644) (lf 1564831) (lf 1564831)) (node (lf 6912794663) (lf 134154378182736) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 15033983168) (lf 5301985295) (lf 5301985295)) (node (lf 90673421184014633310388236) (lf 123159664312398) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 8560081961807954444302) (lf 128106595147973) (lf 128106595147973)) (lf 860241)) (node (node (lf 6641530511650192507012) (lf 1134999475543408668) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 792723704772952100) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 792724797103849504) (lf 123159329734856) (lf 123159329734856)) (lf 3178761)) (node (node (lf 85835946946058649289785356) (lf 1008922875367424030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 3825639449) (lf 81372987424776) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 9002839861568947552294) (lf 16980386013) (lf 16980386013)) (lf 3391803))) (node (node (node (lf 4899151881) (lf 963877533244899358) (lf 4899151881) (lf 4899151881)) (node (lf 26940786647049) (lf 1135017069340327988) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (lf 128108608430249)) (node (node (lf 3288457225) (lf 16913268899) (lf 3288457225) (lf 3288457225)) (node (lf 8707709976289488486564) (lf 891797947497889800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 792714901499150356) (lf 5302231115) (lf 5302231115)) (lf 1135041812513980628)) (node (node (lf 118207768879251) (lf 123158188490780) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 828759098861748272) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 12348489760) (lf 134704470319301) (lf 134704470319301)) (lf 3473689)) (node (node (lf 86441664369572614550798350) (lf 1008905283852206120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 833265998702641304) (lf 90169080578056) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967038111) (lf 7674737344151785357360) (lf 14967038111) (lf 14967038111)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 999903581552459926) (lf 105564391194664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516147) (lf 6789149491433807593480) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 9002947953457562779696) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370119) (lf 138551552622622) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061833) (lf 1135023666410192948) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 7674638245168773726220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368)) (node (node (lf 2214699017) (lf 864778000074522648) (lf 2214699017) (lf 2214699017)) (node (lf 1433647) (lf 1098963530357309448) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1098959680723746836) (lf 1679437) (lf 1679437)) (lf 1135041811574325428)) (node (node (lf 118209782161559) (lf 1135017067729715228) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 1044931880975925296) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 13153894432) (lf 990909030104334484) (lf 990909030104334484)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1135002775152082988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 9002839845076273135624) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 9003056044246666379320) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 105564659540012) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 123158725656648) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 9003056020057410568204) (lf 47834058006599) (lf 47834058006599)) (lf 139104127590605)) (node (node (lf 10134659219) (lf 900825488791502872) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 85221680873486) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 9003056024455457079316) (lf 130306155323533) (lf 130306155323533)) (lf 7986815033)) (node (node (lf 31337759301641) (lf 864783498035396638) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 13959913552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951382) (lf 91270471270436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 123158389784600) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 1135024765384966188) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 127552476479496) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 8781587036667273412678) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 123158390014004) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 1008922878185996360) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 6125057700878335901710) (lf 40136939708425) (lf 40136939708425)) (lf 909421)) (node (node (lf 117108257235091) (lf 864778000342958108) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 90170355646496) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 107762206408726) (lf 1712209) (lf 1712209)) (lf 135255903944894)) (node (node (lf 101165338624136) (lf 900825489194156062) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651826838) (lf 9002641686692668473352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 135250937036836) (lf 1827019) (lf 1827019)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 138549405122588) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1135024765519183918) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624304824) (lf 828739301008474124) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 135255500439656) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 138552155930691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577771) (lf 138553499238486) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 107761669537806) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515)) (node (node (lf 7822230220957885309060) (lf 1008901984511967260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 1062939682415673380) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1044926379994693664) (lf 16309199059) (lf 16309199059)) (lf 3375377)) (node (node (lf 121506572181645) (lf 6420241649148895789096) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107974297) (lf 747672307484590088) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 8781587019075087368230) (lf 16980353229) (lf 16980353229)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 2214846493) (lf 1008916278968647720) (lf 2214846493) (lf 2214846493)) (node (lf 1007659) (lf 8707610875103090622472) (lf 1007659) (lf 1007659)) (node (lf 1892581) (lf 134152230699056) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111941) (lf 878300894658461736) (lf 110512261111941) (lf 110512261111941)) (node (lf 89464347826477860678582280) (lf 918839889314283574) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 9002803818478277361676) (lf 125907840344261) (lf 125907840344261)) (lf 15906726091)) (node (node (lf 5436088333) (lf 1008898685708599320) (lf 5436088333) (lf 5436088333)) (node (lf 61026049777679) (lf 738675560435449868) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7674638249566820237332) (lf 59928551661581) (lf 59928551661581)) (lf 16577880279)) (node (node (lf 118209782210711) (lf 1135019266753003548) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 12349300792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1044943972181000224) (lf 1761367) (lf 1761367)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 1008906383632285740) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 8560172030501967134728) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 9002902928456405270596) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 107213927071788) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 138552156880972) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217785703672605851654) (lf 738668406630514702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598604)) (node (node (lf 14161207443) (lf 1008916277894905880) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 828747553117241358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 792716001010778134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 860217)) (node (node (lf 31338296188937) (lf 7527046288075924013086) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107957911) (lf 15838961772) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 6789194542823244169252) (lf 778333) (lf 778333)) (lf 3424553))) (node (node (node (lf 13221798021) (lf 756694358065217564) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1008906383766503470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 639588115048153100) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 130855172161606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453707914) (lf 123158390030390) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8633859947400709554314) (lf 123158993158220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 8560027918612425900046) (lf 57729796874309) (lf 57729796874309)) (lf 7449944113)) (node (node (lf 99516339658901) (lf 6346436651858344083484) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995961004) (lf 107762541953056) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448841) (lf 8707908120375079010326) (lf 5436448841) (lf 5436448841)) (lf 3293443)) (node (node (lf 221203) (lf 138551351296030) (lf 221203) (lf 221203)) (node (lf 31339772813337) (lf 6493893499862860808200) (lf 31339772813337) (lf 31339772813337)) (node (lf 999920077649821850) (lf 7674638259462424887334) (lf 999920077649821850) (lf 999920077649821850)) (lf 3506485))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 1135007173735530548) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 1062926485121400844) (lf 565315) (lf 565315)) (lf 16577781959)) (node (node (lf 95668115988614) (lf 16912769102) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577765) (lf 698136016694919176) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 8781587005880947834894) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7852433461)) (node (node (lf 30238650343447) (lf 1008905283046899740) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 882796796832153638) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 936845484885409824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3490065)) (node (node (lf 990895282651873420) (lf 1008900885805629480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 9127067656) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054863) (lf 8707908129171172032550) (lf 6376054863) (lf 6376054863)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 123156577239080) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 7674638242969750470664) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 7674737348549831868472) (lf 1876131) (lf 1876131))) (node (node (lf 900812293645844612) (lf 107213658636328) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318121824393) (lf 1008916279908171830) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 8707745985290935238668) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187)) (node (node (lf 5436219401) (lf 1008901984243531800) (lf 5436219401) (lf 5436219401)) (node (lf 91277957943850287122137102) (lf 882790748511567884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 9002839851673342902292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 1135023664799580188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 13154607172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 15838576672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1135017068803457068) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 108860778528776) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 9002947964452679057476) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 123156979630115) (lf 5167620109) (lf 5167620109)) (node (lf 8560118009301034123428) (lf 138552693751892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575462789314) (lf 891790796242812942) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1135037413527748780)) (node (node (lf 46731190542357) (lf 138548666286104) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 10403037198) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 1044917583901622294) (lf 61028197556295) (lf 61028197556295)) (lf 139104060407996)) (node (node (lf 84122774184073) (lf 1008901984646184990) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 630578716770140168) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007711) (lf 8560118002699601379364) (lf 1007711) (lf 1007711)) (lf 3440941))) (node (node (node (lf 1543577607) (lf 878297595318222876) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 138551351427118) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564855) (lf 78074720927756) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 127557308317776) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 15033958435) (lf 3154239499) (lf 3154239499)) (node (lf 59926672416781) (lf 1135024767532449868) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077023240) (lf 6789194530728616263694) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 7315726385)) (node (node (lf 117110136316053) (lf 7527028272577902870556) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 1007648) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 11006148640) (lf 14027423944) (lf 14027423944)) (lf 3482023)) (node (node (lf 1269899) (lf 1135019266887221278) (lf 1269899) (lf 1269899)) (node (lf 3825655833) (lf 8559928836122088685576) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 7674674288259443916838) (lf 6241755165) (lf 6241755165)) (lf 3473719))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 7822320306140008218676) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 6125057699778824273932) (lf 1614019) (lf 1614019)) (lf 860233)) (node (node (lf 3288457229) (lf 138552692867139) (lf 3288457229) (lf 3288457229)) (node (lf 130304812884133) (lf 792718755695558664) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 9003056021156922195982) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664461493)) (node (node (lf 47832447049751) (lf 900825489059938332) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 1044926383417786406) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 1098975073886666784) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375385)) (node (node (lf 86440483642843358226989070) (lf 1008901985317273640) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 7084382990303170461848) (lf 6125057697579801018376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1843423) (lf 8560118009296671146032) (lf 1843423) (lf 1843423)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1135024765116530728) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 9002803816279254106120) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 138549740724264) (lf 5033287691) (lf 5033287691)) (node (lf 128104447402121) (lf 138550679552054) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 127552744914956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315497005)) (node (node (lf 10035389090458612383752) (lf 1135006072344838168) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 131403519221927) (lf 1044920335097200652) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 114359142055956) (lf 130305886871749) (lf 130305886871749)) (lf 7986913385)) (node (node (lf 18143619768341) (lf 6346436652957855711262) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 936857584546742342) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 6494001601647080685604) (lf 135804653068487) (lf 135804653068487)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 900809545872900120) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 123156845674540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 8560226073697495678984) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 138551552753710) (lf 95118293049483) (lf 95118293049483)) (node (lf 8560118009301034107016) (lf 1008918480139419720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035945575395639430) (lf 1062927584633028622) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943791)) (node (node (lf 83418980840616371656237074) (lf 138553498730520) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 401453) (lf 792718756500865044) (lf 401453) (lf 401453)) (node (lf 100948774286038799349235726) (lf 96767089967126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16510730462)) (node (node (lf 84122707067016) (lf 1135006072747491358) (lf 84122707067016) (lf 84122707067016)) (node (lf 7010591510958326464662) (lf 7674476113383164837896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 8560181053094384680996) (lf 1810643) (lf 1810643)) (lf 3408175))) (node (node (node (lf 4764852231) (lf 918841536836894748) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 963865983540903982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691389105) (lf 8707538819708075819020) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118569510) (lf 9003074071839315427408) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 43433863667727) (lf 16913006755) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238059478307651596) (lf 138552827101262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 8781442890692871716878) (lf 110514274869385) (lf 110514274869385)) (lf 860209)) (node (node (lf 7822122132367603810436) (lf 864785696924467228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 828752501791981604) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 828753594659684384) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 85837127537679366701088780) (lf 1135023664933797918) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825541145) (lf 8559955857719852957704) (lf 3825541145) (lf 3825541145)) (node (lf 15101304989) (lf 7674737338654227218470) (lf 15101304989) (lf 15101304989)) (lf 3473723))) (node (node (node (lf 4899282953) (lf 123156242350110) (lf 4899282953) (lf 4899282953)) (node (lf 57727649128485) (lf 1008918478797242420) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 8560027917512914272268) (lf 1613893) (lf 1613893)) (lf 128108474212521)) (node (node (lf 5435940873) (lf 5829873772398985314328) (lf 5435940873) (lf 5435940873)) (node (lf 8707655931444491223180) (lf 936833943771676680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 828743699054985236) (lf 15772262603) (lf 15772262603)) (lf 1135041812513980596)) (node (node (lf 100615985504407) (lf 138551351279644) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573461) (lf 882802294390292528) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 1044936275599491104) (lf 134704470319253) (lf 134704470319253)) (lf 3490073)) (node (node (lf 86441664369572064459407374) (lf 1135006073418580008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 8560027915313891016712) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826975) (lf 108863462883376) (lf 1826975) (lf 1826975)) (lf 3539277))))) (node (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 999903581552459918) (lf 954868685393788968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516139) (lf 7674593206973476683784) (lf 516139) (lf 516139)) (node (lf 15101313232) (lf 127555160834096) (lf 15101313232) (lf 15101313232))) (node (node (lf 110512261111943) (lf 774711505823563816) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728186064937) (lf 1135024765921837108) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 96766418878476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108541313192)) (node (node (lf 3288440841) (lf 1008893188150378520) (lf 3288440841) (lf 3288440841)) (node (lf 26941189316623) (lf 698136016963354636) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 90169885884436) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 100615985488019) (lf 918820091125661724) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 1062946279485440048) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 1044942872669356064) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 7527082324569524437036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7305793433487435923464) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 7674737355146901635140) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 138551888445512) (lf 128105521160357) (lf 128105521160357)) (node (lf 56630687899719) (lf 9003074034455920082956) (lf 56630687899719) (lf 56630687899719)) (lf 139104127590573)) (node (node (lf 12013707411) (lf 954868684320047128) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 738675560569667598) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 9076843000750429503508) (lf 130306960629957) (lf 130306960629957)) (lf 958569)) (node (node (lf 18143619751945) (lf 756691604051656734) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 1044949473161969744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 8560036937906308562980) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 138549405089816) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 138553498894380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 9002947965552190685254) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 138550546030644) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772000427) (lf 1135023667752370248) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 6493992582353198022670) (lf 57729796874311) (lf 57729796874311)) (lf 7449976881)) (node (node (lf 99516339626131) (lf 7526983236581629083676) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 91269867290656) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 108861718052886) (lf 5436465229) (lf 5436465229)) (lf 3162371)) (node (node (lf 1269787) (lf 105563720106014) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 639585916024897544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8707908128071660404772) (lf 1826971) (lf 1826971)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 138548934631452) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 138553498910766) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304816) (lf 936825693675978764) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527))) (node (node (lf 86871016292486) (lf 138552156905548) (lf 86871016292486) (lf 86871016292486)) (node (lf 130303739125925) (lf 96767426125872) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 108861181181966) (lf 114912455598217) (lf 114912455598217)) (lf 16577880275)) (node (node (lf 1237015) (lf 1135002774078341148) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1071946881670430756) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 828759092217905184) (lf 14295916691) (lf 14295916691)) (lf 3408145)) (node (node (lf 846763051944411276) (lf 864785697729773608) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 792708304429383688) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832738461) (lf 9002947947960004640806) (lf 14832738461) (lf 14832738461)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 2214846489) (lf 1135017068535021608) (lf 2214846489) (lf 2214846489)) (node (lf 94905178124558540946620442) (lf 9002758780282980319240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 135251742343216) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 878301994170105896) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 105565330718774) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713432342661) (lf 101164465455116) (lf 112713432342661) (lf 112713432342661)) (lf 15906726059)) (node (node (lf 5436219405) (lf 1134999475274973208) (lf 5436219405) (lf 5436219405)) (node (lf 91276186993368266130636814) (lf 747682759690207244) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 9002803822876323872788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577880247)) (node (node (lf 6715326495144419672198) (lf 123155771932700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 1044936279022436408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1107994367903711264) (lf 65426780905495) (lf 65426780905495)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 123158188621868) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 8707745983091911983112) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 114362363281476) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263563) (lf 123156846370860) (lf 1946263563) (lf 1946263563)) (node (lf 128104984289417) (lf 15033958478) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217821732469624815622) (lf 747675606019473422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1135037413930598572)) (node (node (lf 7748434236364146507923) (lf 1135017067461279768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 882790748645785614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 828744798566613014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104597410012)) (node (node (lf 10330428900450345598996) (lf 1008900885134540830) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669491) (lf 16375832692) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 96768029491236) (lf 761931) (lf 761931)) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 878294296783290396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 1135007173332877358) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 6051171644292049518604) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 134153707094086) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 138551552819254) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 138552155947084) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 6494001589552452780046) (lf 44535120437257) (lf 44535120437257)) (lf 909393)) (node (node (lf 117108525703317) (lf 6641584557038233780252) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995961000) (lf 108862053597216) (lf 105564995961000) (lf 105564995961000)) (node (lf 663629) (lf 747687700647411744) (lf 663629) (lf 663629)) (lf 3326211)) (node (node (lf 1286299) (lf 1008916278297559070) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 7231763262812585050120) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 96768163708966) (lf 1810525) (lf 1810525)) (lf 3522869))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 954868686199095348) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 1071933684510359564) (lf 581699) (lf 581699)) (lf 16577781927)) (node (node (lf 783713206178758790) (lf 16912072771) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915728511117) (lf 85221278220296) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 127552879132686) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104664576213)) (node (node (lf 47830836387863) (lf 1135006072613273628) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 891803996086911014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 11811553312) (lf 1744981) (lf 1744981)) (lf 3522833)) (node (node (lf 8117414155484147122316) (lf 1135001675372003368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 1044909887320227848) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 9003056034351061729318) (lf 6376054815) (lf 6376054815)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 1008922876038512680) (lf 1351843) (lf 1351843)) (node (lf 1548443) (lf 96766150443016) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 108863999754296) (lf 1925351) (lf 1925351))) (node (node (lf 900812294652502150) (lf 963877533915988008) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104984289447) (lf 1135017069474545718) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 7674737324360576057356) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610)) (node (node (lf 5436219425) (lf 1135002773809905688) (lf 5436219425) (lf 5436219425)) (node (lf 97318524510351) (lf 891797947766325260) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 107762072190996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 135805189939383)) (node (node (lf 7896026205551489900678) (lf 1008923974744850460) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1044942876092203076) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 16375513120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 7822338316140471222316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 8560181037701221892104) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 123156979802158) (lf 5167751181) (lf 5167751181)) (node (lf 8560081976655523119240) (lf 123159665180758) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 963880284776317062) (lf 936826793187606542) (lf 963880284776317062) (lf 963880284776317062)) (lf 1957999)) (node (node (lf 46732801155093) (lf 1008922874964770840) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 1044920335231418382) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330887) (lf 1098960780235374614) (lf 61029271330887) (lf 61029271330887)) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 1135002774212558878) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 6051162634893771505672) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 8707691955289546227748) (lf 680011) (lf 680011)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 105563585798172) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 1135017068937674798) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 8707502790911056789516) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 129756331606096) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 15033958563) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 138553499156556) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532530700077006856) (lf 7674638246268285353998) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 893009)) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 127553751547936) (lf 12282405043) (lf 12282405043)) (node (lf 15034097868) (lf 1044925280483049504) (lf 15034097868) (lf 15034097868)) (lf 3514795)) (node (node (lf 1286173) (lf 123155906150430) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 8707502788712033533960) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 8560118003799113007142) (lf 15101305045) (lf 15101305045)) (lf 3211577))) (node (node (node (lf 1677795335) (lf 900827138461597726) (lf 1677795335) (lf 1677795335)) (node (lf 57727112241161) (lf 7896107282434980642868) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 6493992581253686394892) (lf 1630403) (lf 1630403)) (lf 860201)) (node (node (lf 5435940877) (lf 138552827101251) (lf 5435940877) (lf 5435940877)) (node (lf 130303739076749) (lf 828747552714588168) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 82473304375316) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664330421)) (node (node (lf 87421443301523) (lf 105563585888284) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 1062940781927301158) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 891813885987192864) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3408153)) (node (node (lf 86441664234464075638292494) (lf 864790095776350248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 864792845495992488) (lf 6493992579054663139336) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321375) (lf 7674728336952530599984) (lf 15101321375) (lf 15101321375)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 138553498861608) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 101164197019656) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 134152767569976) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 101716705222821) (lf 1135023666544410678) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 129751768203276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127639757)) (node (node (lf 10035389090458612367368) (lf 864791194214252568) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 131403519221903) (lf 1062934733606715404) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 127553281785876) (lf 130305886871693) (lf 130305886871693)) (lf 7986913337)) (node (node (lf 13745439023113) (lf 6420223629252828135454) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 13288824902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 6789149506826970382372) (lf 135804116066455) (lf 135804116066455)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 900827138058944536) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 138550008463404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 8707800026287440527368) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241445) (lf 114362497499206) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 900827139937992756) (lf 112710479093899) (lf 112710479093899)) (node (lf 1400875) (lf 1135019269705793608) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1071934784021987342) (lf 1646665) (lf 1646665)) (lf 16040911023)) (node (node (lf 83418980840616371656237060) (lf 6198817663272125448220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 401449) (lf 882790749048438804) (lf 401449) (lf 401449)) (node (lf 100949364581849158054887438) (lf 8560081966206000955414) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16510730430)) (node (node (lf 101165338640532) (lf 864791194616905758) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651925158) (lf 76974940848136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 114360215797796) (lf 1810635) (lf 1810635)) (lf 3440943))) (node (node (node (lf 4765048839) (lf 85767142006812) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 123156979892270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557171377) (lf 738667307118886924) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723245044522893318) (lf 16913006659) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 90673421238059478307602444) (lf 16913268814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 9002803819577788989454) (lf 128107132035271) (lf 128107132035271)) (lf 13577299093589848621104)) (node (node (lf 7822230220957885309074) (lf 7527046286976412385308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 882795697320525860) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 891803990382395424) (lf 7718215763) (lf 7718215763)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 1008923974879068190) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511025036863824265240) (lf 9002677715489687502856) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832804045) (lf 108862791794726) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 123158389833758) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 1135019268363616308) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9002749775282748817420) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542600)) (node (node (lf 3288604687) (lf 864776900562878488) (lf 3288604687) (lf 3288604687)) (node (lf 8707709976289488486540) (lf 10402988040) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 9932374036) (lf 13758980235) (lf 13758980235)) (lf 1135041812513849524)) (node (node (lf 118208171548823) (lf 7527172387765978988572) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 891809493645049904) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 1062950674377408544) (lf 134705007206597) (lf 134705007206597)) (lf 3375389)) (node (node (lf 105014031999119) (lf 1008906383363850280) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 8707601867903835865096) (lf 516157) (lf 516157)) (node (lf 123709958095056) (lf 114361021104176) (lf 123709958095056) (lf 123709958095056)) (lf 3359055))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 123158188589096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007679) (lf 91268592222216) (lf 1007679) (lf 1007679)) (node (lf 15101296848) (lf 129754184122416) (lf 15101296848) (lf 15101296848))) (node (node (lf 92919001325701) (lf 878296496611885096) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 138553498959924) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 8560081960708442816524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108407095464)) (node (node (lf 5435924489) (lf 1134993977716752408) (lf 5435924489) (lf 5435924489)) (node (lf 61026184060967) (lf 698139315498287116) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 91269397528596) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 118208171532435) (lf 7822338307344378200092) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 1071953478740197424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 1062957271447273504) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1008905284120641580) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 7674728314962298044424) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 108864805060676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 112163071574092) (lf 128104447385737) (lf 128104447385737)) (node (lf 47833655336967) (lf 675618011578810382) (lf 47833655336967) (lf 47833655336967)) (lf 130307497500845)) (node (node (lf 14161191059) (lf 123158188458008) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 747682759824424974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 9076897043945958047764) (lf 130305886822541) (lf 130305886822541)) (lf 958521)) (node (node (lf 31338296188949) (lf 1008898686111252510) (lf 31338296188949) (lf 31338296188949)) (node (lf 93696104730988573316399126) (lf 1071971070926241872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 8707610890496253411364) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375401))) (node (node (node (lf 11074183301) (lf 138548666195992) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008905284254859310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 134149546344456) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 127556637229126) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095354028164) (lf 138550545244212) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452171) (lf 1135024767264014408) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 6789140487533087719438) (lf 44535120453641) (lf 44535120453641)) (lf 909417)) (node (node (lf 117110136283283) (lf 1008893188418813980) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544936) (lf 96767425511456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436465225) (lf 114359276273686) (lf 5436465225) (lf 5436465225)) (lf 3195139)) (node (node (lf 237595) (lf 954868684722700318) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 6051171642093026263048) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 9003056033251550101540) (lf 1728667) (lf 1728667)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 138551552606236) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 864791196093300788) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624272048) (lf 9395503116) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 117660831105102) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915728511141) (lf 129752774959212) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 114358739402766) (lf 128106595131529) (lf 128106595131529)) (lf 16577880243)) (node (node (lf 30238247673875) (lf 864790094971043868) (lf 30238247673875) (lf 30238247673875)) (node (lf 64325255864357) (lf 792724804284579878) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 882802288551657504) (lf 14430134419) (lf 14430134419)) (lf 3440913)) (node (node (lf 990878240020267148) (lf 7527046293573482151976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 828737101985218568) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 127554489745446) (lf 16980353181) (lf 16980353181)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 1008918477991936040) (lf 2214830105) (lf 2214830105)) (node (lf 1564861) (lf 6789194527430081380360) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 9003056039848619868208) (lf 1990885) (lf 1990885))) (node (node (lf 756688309476966532) (lf 107215269986344) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919941079177) (lf 123158188703798) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 8707691942095406694412) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 3288604681) (lf 1008900884731887640) (lf 3288604681) (lf 3288604681)) (node (lf 91277957880799342247591950) (lf 792718755963994124) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 101165002326036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 138548934721564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 891820488761327684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1044949469739221024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 138551351410732) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 9002893888271801679880) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 8560226106682844512324) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946263557) (lf 123158389948460) (lf 1946263557) (lf 1946263557)) (node (lf 128105521160329) (lf 16913006670) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 792711602964267022) (lf 127008023060679) (lf 127008023060679)) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 1135019266484568088) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 891797947900542990) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 891795194289324054) (lf 44535523106831) (lf 44535523106831)) (lf 139104597409980)) (node (node (lf 10330428900450345598984) (lf 1135001674700914718) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135802505339063) (lf 1062977065811017832) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 8560081973902582349860) (lf 1007709) (lf 1007709)) (lf 3375405))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 105564793847854) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 6493893502061884063756) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 135253218738246) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 112163071557699) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 1008922878454431820) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 7674593210272011567118) (lf 57729259970569) (lf 57729259970569)) (lf 909361)) (node (node (lf 99516071190661) (lf 6715371533333206204444) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995944616) (lf 114359611818016) (lf 105564995944616) (lf 105564995944616)) (node (lf 663625) (lf 792723697592205344) (lf 663625) (lf 663625)) (lf 3350935)) (node (node (lf 1302683) (lf 1135017067863932958) (lf 1302683) (lf 1302683)) (node (lf 31339772715033) (lf 7674485120582419595272) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820749) (lf 8560081975002093977638) (lf 6241820749) (lf 6241820749)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 105563720015902) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128487) (lf 123158188687412) (lf 57727649128487) (lf 57727649128487)) (node (lf 614467) (lf 1098955282677235724) (lf 614467) (lf 614467)) (lf 15503777959)) (node (node (lf 1006739465) (lf 16913031246) (lf 1006739465) (lf 1006739465)) (node (lf 130304007577741) (lf 738675560167014408) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 134149948997646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104664576181)) (node (node (lf 47832447000599) (lf 1008906382558543900) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 936839992360697894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1044931877552914464) (lf 64327135043605) (lf 64327135043605)) (lf 3358995)) (node (node (lf 1302559) (lf 864786797241417768) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 1062924286098145288) (lf 101716973658265) (lf 101716973658265)) (node (lf 6375989279) (lf 7674674293757002055728) (lf 6375989279) (lf 6375989279)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 1135023665604886568) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 8560081958509419560968) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 114361557975096) (lf 1990887) (lf 1990887))) (node (node (lf 900812294652502148) (lf 123156577935400) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716168335497) (lf 1008918478931460150) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 108861046964236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941613)) (node (node (lf 10035389081661311385608) (lf 864790094702608408) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 131403519221931) (lf 936833944040112140) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082885) (lf 108861583835156) (lf 114912724082885) (lf 114912724082885)) (lf 1112522164304265398)) (node (node (lf 7896026205551422750854) (lf 1135024764311224348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 1062957274601717828) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 16509747232) (lf 135804116164807) (lf 135804116164807)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 1008918478260371500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 9002902895471056437256) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 123158389964846) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 138552827969622) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035937878814244998) (lf 9529720846) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449927727)) (node (node (lf 46732801187861) (lf 1135023664531144728) (lf 46732801187861) (lf 46732801187861)) (node (lf 401455) (lf 1062934733740933134) (lf 401455) (lf 401455)) (node (lf 61028197523471) (lf 1107967979624333334) (lf 61028197523471) (lf 61028197523471)) (lf 16577847519)) (node (node (lf 101715094462601) (lf 7379508364282998194206) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418967) (lf 6124949611188743929864) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 9002839860469435924516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506477))) (node (node (node (lf 4764803079) (lf 107215269888028) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 1008918478394589230) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564847) (lf 666609712812425228) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 130855843250256) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301854223) (lf 15033958467) (lf 5301854223) (lf 5301854223)) (node (lf 90671650296583557193433100) (lf 138552692867150) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 96766553096206) (lf 114912455614661) (lf 114912455614661)) (lf 892977)) (node (node (lf 117110136283269) (lf 1008898685977034780) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 747687708499165220) (lf 12148170899) (lf 12148170899)) (node (lf 15034097864) (lf 1098968476816801824) (lf 15034097864) (lf 15034097864)) (lf 3547567)) (node (node (lf 18143888187405) (lf 138549068939294) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639465) (lf 9002650693891923230728) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 8707691956389057855526) (lf 15101305037) (lf 15101305037)) (lf 3359035))) (node (node (node (lf 2751668233) (lf 86866653634590) (lf 2751668233) (lf 2751668233)) (node (lf 31339370061861) (lf 1008916279773954100) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 6789140486433576091660) (lf 1663171) (lf 1663171)) (lf 7047028777)) (node (node (lf 2214715401) (lf 138552827994198) (lf 2214715401) (lf 2214715401)) (node (lf 6936768500368374268044) (lf 882790748243132424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 738671705165398036) (lf 1663051) (lf 1663051)) (lf 134705544077493)) (node (node (lf 100615582834835) (lf 954868684588482588) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025331) (lf 1071947981182058534) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509764628) (lf 936849882931986464) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 7822230227550390878248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 864792845495992472) (lf 6789140484234552836104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827031) (lf 107763951239216) (lf 1827031) (lf 1827031)) (lf 3391821)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 864786797509853228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1400987) (lf 8560117987306438590472) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 135252279214136) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 878297596391964716) (lf 11476770955) (lf 11476770955)) (node (lf 97318121808009) (lf 1135024766056054838) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 134149814779916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127639725)) (node (node (lf 1543675923) (lf 1008906382290108440) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 698139315632504846) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 134150351650836) (lf 130306155323589) (lf 130306155323589)) (lf 974953)) (node (node (lf 18143619768329) (lf 6641584558137745408030) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123407855654) (lf 1062958374113345606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 7231871364596804927524) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 83568118751256) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1008922876306948140) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 8560226107782356140102) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 98961281540148) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485291) (lf 123158724722760) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1098956382188863502) (lf 44535120453701) (lf 44535120453701)) (lf 131407344877742)) (node (node (lf 86321931657363) (lf 6346391615862070296604) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 85222217744406) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465358) (lf 8707655918795945803798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16510599358)) (node (node (lf 828746454143238280) (lf 1008906382692761630) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 8559919828922833928200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 127554355527716) (lf 1810587) (lf 1810587)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 123156242333724) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 138550142681134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 747674506507845644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 16913031360) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390292645) (lf 1135024768069320788) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 9076590795872761413646) (lf 114912455614601) (lf 114912455614601)) (lf 16577896691)) (node (node (lf 7822230218758660702340) (lf 1008900885000323100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 11007123492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 936839987327189024) (lf 5704933395) (lf 5704933395)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 1135024764445442078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115288719541) (lf 82472499068936) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 114360350015526) (lf 16980353237) (lf 16980353237)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 138549405138974) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 123157382545460) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042086981) (lf 6494001588452941152268) (lf 55531042086981) (lf 55531042086981)) (lf 128108541542568)) (node (node (lf 5436088335) (lf 1008892088638734360) (lf 5436088335) (lf 5436088335)) (node (lf 8707709974640019669132) (lf 1044920334828765192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1044916484389994516) (lf 15772246155) (lf 15772246155)) (lf 1103514964915290292)) (node (node (lf 100615582834823) (lf 900805692616146972) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447573) (lf 936845489918836784) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1071957873766367264) (lf 134704470204565) (lf 134704470204565)) (lf 3391773)) (node (node (lf 855771350710796430) (lf 1135007172930224168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 9002749773083725561864) (lf 499763) (lf 499763)) (node (lf 123709958095056) (lf 8707800048277673082928) (lf 123709958095056) (lf 123709958095056)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p24257 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3e1c98411071d3e562ea8f938be217fa405c07110151bf62a886fc9f23138c31d867c9f1f16e47c6c4530e7d3e2e6bc8195835233f20c8c195002a06427c4cf891f16355413e8d7a9f170a041448d509f132fb45f3827f17c13e1e10a804304691c0e09181588dfb17542ff46b38e06183c37e46b18d6618343584f85881e1d023dac8270f693e0e3758ab29f03192411e4f7f87720ed41594f7d813a03127bdc6df0df53de636f86450df53dde1d78f75875a10827b9c44f07753dc6091818e8e531ca46464f6b8a923daa7b7c72b19d93db63fb88330ffd3dae06c86b919d52b2e2a4854d15953da622584629ecf02d44c44f658c823b02394cc9f0e52326a110c21100620b541104f638246057a7b0c09d01cd3d7e04e80e29ebb02740644f5b9d5e1084373835e9eb31b7c37f4f57921e08344d64f55889611927a9c0e70586027417f4f5188e617542eb849e9e9f0d147a6c42b1e9711342324607868a1192302c6070b7218123e8c82d0fa13d267a488ff041624127a4c20d041e251a7a3c927041a27227a2c2f906020b0c06341eb839a07aa7a1c5f50bfd240e7a188fd0416240a7a1c20d041e250a7a0c09d018d3cfe0e981cd018d3cf604e80e49a5334a47024f3b84320b0c0124f399cf20fc40ac4f378892117a79ac3030d7d3cce00b8626895711b42554e1f9cd21ca470f4d1187ee3442798c35508413cbe38e8e1a9e5b0a5c334806304b53cae15182f69e53005400d80e49e4f0b041934807905a201a792c65d0cfd120e23584828fd320bc3f44f239e463c946b182631aa93c9613d826f1a993c8e6a78d6f04d23562790c20f19f13c7e10882209e3b01840484f1b820604440878c829e330c9c35f4f1788d618ac26584829e2b1afc16084209e270b8c21046e18dc2172a788c2c10146038a787c6f50e613c36091815a819f17ec22c87408197032c00580ce9d1711447454f0b8bee1c4c39f4eb58392110c0b581f69b1b072422280db03f11bc637886ed0c4d080e0e782029aeb11342f9873f0cca10bc2ec87330d1211a228ac5f31ad1144628885ad0a2935a622687408ea317b40e4820d02da07d42c9c5930ea21e2a6b0c999041e24ea6aec927041e25e23a4c5e30e6511a639887330dbe058e31f862682bb0574006816288cf085401e864707060a8c11d409788d2103c2334095812e002404a4747800e1d243a34d2f8d1e140228cc0a10a32032225dc06f097534ae1a08eb48eef20b43bb44bb88ea167433584ba9a5337c43918e0c9967115c3a1425f8c76125a075c21707620a6412e405380a6015402b8051009e040c08280eb196634bc6b48d5d0632085c7858d8b04be19b46c687231aea0a441d8825684bf3c2c6c582171e1a097c6ba83b90e46363259fc62d044103ae082810300a60154028804f08ea358459f8ca71a5234ac18c866f01d612ec76685f908a2080a6b0c10502060154028804f1ada35847888f0f196d3c4618c8cb69e1b085c7864f0f9d9a19bc23a80eb031612ea786c291076209722bec4530e7915e62bc857d0b953c2e10b8663052a096a784c6390cfd3c1e36f83b50e2d3c161ae84209bd3379c3918de89e070d541de4f01886a10e411e4eff859a0d2a77ec12303253bee23982150096009277cc5610b952ce659c85ca90631924025849a8fcb206c3f2479590621e5277bc6df0e2d3bd626e8ef38cc23bc23cec12508411d3e3a7879c8153074c05444b588ea12d2778c475096d3bbe3338eed8cde0ca2770c4751dc13bae7628b289dd308a40124ee78bde28ea772c7530f193b8e12f86690cda1d0a770c66f096d3b7e336825c9dbb085c12f4edb824606320a8c5510bfd050e0a1815100493b66160832a83d317840f44ed78bba160a76ac66b1da711d425d4ed188ea19bc25d4ecf839a3b3a766c2170cde097a415c72b0db91d7e415875e904710bc232480f839a3b323fec8350ff91dc641187708f9b1b7c37c47578eae1f323f1c8310fc5202e337825c900320d440547538ea620023d8c8330f611d463a8880e9d8707347614ecf8bca3b3621681ea9d971f9440d879a9d9310ac75540c38bca030a763c7c7105a1e02761c5e71d853b160e781d301c93b0e21d81ea9d831a243564ebf86863aca75ec2c106513aee32f867c9d730b04353822b05f11a1e6c887291af11a16342860b0d0d3ade19e807717c920963a988249d6b10ac22f4eb387e2117a758c3ed1ced3abe10c821b08413ab62d6876d0a7e1d5c4014eab85820bf23cfc79f105e1f82754c4390d521cd2753c05f0126002c072477f8ea61da408c476b90661dfa3aac7550ed53a961fb8d649d47089c21882f6840b038410247c590661f12750c47708f2172a74fc35306dd3a762ad85749d37156c2c94e99818208c417f4e9786aa3a561608431084139ee2d58e7a9d2710cc748c14b1cd932066408103181d3a3e188840907413a360a981c29d17073c0bd82029d13191424e4e878f263a16417879e81d303a400980ea9d0705fc0e047bf904e1efa3dcc8350f713a0609180249cff073c1024e7d80be03923c3c8350f0d1e3e40e878e9cf716b429f4e7987d639de214845e81870734061843703d539d60e380b103be39ce08c8e718efe20cc3b241e9839a05340f44e6f8c3a18540e7820302fa05ec38b4e6d839a07a2735c08d0385) (q (ReplayFast.packedGroup 6 0x28423b505d8d220b2a82dc61d0c1a1bfa82cc45d0841415e14e838304754156025849c903f135c40f47d98c561f627d2c63b09c6207e022881e8fb3121424185cf0ab6144c3fb87d88cab19547d2463386ce18ca779c06f1de5414e31a8482a093198482446338c66088a828c4e30d011a5627d8694a09f019c7a95033897a40ca826c5d90e65412e1308684a09313741c9504785be1082822c4bf00b100c601882cf1e3d410e01a836504454106323823aa07f16e42d1503d88623aaa81dc1771e7540e62e085fea06f1f9c3a78222a06b017432c8fa4a06718d478f8ecb090940c67de825b04760c8c11c502f8c9208ea816c03f09ca024a815c649047140a603081b7011d409e01e82349faf01947eb5025829610cc2f28e6ca0470c7407350218c9e09d41234f9d864a19a476e4d39864a20ba2b4cf9d1a7104b62b486e702591a361f3845e813f1a3404f501f86aa0e2280ec66d04b50b2616486268aff15fc24f501b8c2a1aaa04fc09f0595406632e8fb4a02f197480ac6370cfd404e2298420a0230c8c1fd500f8bb21cb21d5c3ab0325403601c808ea017112423150098cce3b4a3d2c5d50b05016602c87a4a00f1164802c5fb1cfd400e07f8d549aeb00cc6ba46318c621212800c305048d3f0620783c48d07197c3414faf885a39b27cec58d1b8520d641a8db31b3a09bc6d54f858526018c4194f2f8bea0802771c065096920b6032882c9d731d2c3d14e7580b20c143278246967f2cfc6a94d758a0e3c5a3d2cf850cb20c143d24cc98bea39fa59fcdbd01fe33220f3c5db03cd1e963f787a5048d20d641a8daf04d6369241ac273050a366a419c31b105f19a412d466f8416260225cc66f097120b633084b88b4f19942d34827884e39d2410c2171dc51a1e3438d94903f11cc800481d80be3fe240dc6371f8120662398f9c902f01747d748158e363cba3fcc211167d06560d581948fbf35d428a41dd838e07720f9c1c903e507e60e481f8844b084411242238422088a0efc1c703bd07860e381e083b3071c0ec41db838e076a243c46b090d07ee0e481fa83ef07240fb41f5839207d2125c213049512b623684ac848f084c123424584260912102c45504091f7619f8eb8895311b425447918fbe1e423c2c7df0f091db63ef876c8ef720743bd474d8fba1d323a5c81b0e951fb640d87ec8fef209c3fc47f3904e1fca3d6c8270f591da641387688cb720b432d47f1905a1fc23e3c82d0f8d1eae41687aa8edf20cc3b7474590661d123edc8330fed048641a81208f9f20d43e74007905e001a32dc8210cb5182640f86088b6f205c2db47d9903216da3b7c8150b6d10363ed840c8e8b1f6420641218ede0482003c745000d1d2e3a580068e9b1d340034f858cb2017429784aa8a6f199c259405b80b614da1e1c47507850e4e23a83929f0308547c042218c5e0882697c5f31f0911de23b8d2e9b1b17bc6c64d2b889234aa780c2151e01097e239825e825b074409642cb84320b2a12dc21704b5096610b82588a0311dc28041e5839a07920f3c1cd03cd07b60e681ec847b085411e423b842a08ea11bc215046d08e610a823884af085c12b449988e6126224fc473093d12e623a84b886bf086c1af456b88f215aa11ac215046908060e78200840f073c10341ff839e07fa24dc4730935125e23984969dbf01b476f4fe38cd63f8a075c06d01d53c2e2298f0a9d9b01c4766483188e620c2754c5e31d514006290849a9fff107420c83bc9ffb0fe421483fa9ff715842cf43018526024a17dc2fb08260c027fcc2a9011d3fde0328ed29feb01947e3c6671de13cb634486aa9d2f19047e34323889e3a5a12ec29700c6085c7968669063e0c8c12e47a58fba1e927f9c5bb0b3d097612e8ff1875210827f5c05f1fd53fbe0308193001a023a7f6c6650d12189a7f5c08f0016039a76fc21707723b7a1d9c217076619b412c468b842e1a2a402c83310093b460388ed09fd3049c2e5448588d61212124c21304913f9e3328fb49017085c4054fa584263e92405c3b110153f960358ed29f6f10a4232468b8cda3eda2cdc68b0b95165e2cd85969fc711d4037859d097112de23a8065096d1d8641787609fc317cc30147d7906a1f5c2064fdf862e10827eec31501d13ee632f87170c1e19fa329c6371f7114de329853709553f6e30e86be9f5f0e5c7d74fd9807602427ebc4750cc2138425b4589842e202a2c3c5870b76162224ec47309393f5630686be9fa718e47df4fd18072024a7e7c413064d3f3622383bb0822117a7e3c473008a3f1a7e5c31508410dfe1bf837508410ebe1d683af05c13f2630c861b00493f1e293849a8b2f165c2e54fc58bee1d027e1c1b507f13f0614a867e9f7f197c33f4fbd842e09727ddc66109b218ec3414fb98d121aba7dbc3b304b93ed634486be9dfb06d477e4fb38cba1afa7d1cfa30d553ec616484209f5f084c32c824881d7198c0754fad860603b27d5c2a901293ea622c82ed8bf6080a170c2ed05c210827d3c7170cca1452294c6030b8614a27d2c307048d3e8e30e86f88b4f1aec31345a58b4a17042d34fa180e23b827cfc5610b453e7636f86450c4d3a262398e889f3701fc3aec81b0eb90f0e335806509710f061e0841707853d7601c8f5c9f330034004818c9f2f00240c744b388ea12ca1c9c06b096d) (ReplayFast.packedGroup 6 0x2d9c24d84e509c62bcc15a8267110921465878b85082a107c17e85c903a207342df81d3042a3bec012852d16f6142c45380b110b514160e881d310a500ce0198415083e0bf442881d103a6141416882d31616085401282d31d8a2c3420f8415083616fc1938b05060a1ccc45d48538472085430880248a0b105420f82fd10a200cc28285bf0b9214b4762885290db07440e988a5114e0092429c41f03a2106c0e981cf064e22744368025115221ac42988a490db073c45588a710da214e06d8b2d0a162c123f6c7ed04f609bc5ab47ed96c2098c5b9450583a6074423980250c42186c20d8ec522321afa019c415083e0bf442881d103a62c745ba8033004a0854309861b16c60b3c13188850fda2e5c3ff8b9f10a614143d0879520be19f45d74853842a2c7420a841f05fa17242df8853114a14ac27184e50569214e0e680b3109d1ffe77884db09b20ad23f6c415083e0bf410a8b63163a0b3c0e6884f0b9216fc23d852d01662292282c1d3039e196402e87ec8067105420f82fd10a22dd458e86b503a6073c2398475172e2e7c019865900ba14145b182cf0c6a098c78f87ff0f25141630882390a0a2ebc1538b008fff3a143f6d0011f5914161308b7508ea2e7c02e865908e62e5c0198ae7083e07140e6841b098218ac73a87e50fda12142418d75095612b42e785050ab617ac3b787ff0a7e0344182832710a602dc44f4e7580ba19640e981cf0f4639d47d6c2471f5a2cda428c5c903a216fc0e98217004a11cc308852d0dae2c744288b6304720a3c580c105160121460e682cf114e02cc428489d83a2074c44f889d004944960e981cf01f2039458241f582da07d2787c5df086a3c3a891c383046d448605b81dea23f09341f482b8a23b190431f8580a2371a3c2e551198432085c19351179d86010487651158ac2160a889c3872209444637786f30c4d443e19c80770239443622885f90316080a885c6170c161bfa100c5f902fa080271fc53b10231d4c4084e2f8bf205f410142dd88a206240ff42d985ba100416c4875884e02c40ef46e19c5e30ec2618e3e86e30dc443a86e1041a248a370c3710dc22a8a876c5e721d944262f3843b0e61437e2f390dea20b191c11e4ac98bce44124e1c5f70e7d1b861b8887513861b8456443c1849a0f02370ce930bb607342f98aa508763b0c876910303d21ccc39881490c7e1b82883c4570e813a4e2ed8e92a20b052c87651038bb23f82876c43b1cd9430621d8ec30a461d22767c35301ae4342564c20b12e52b0e3758ac49577113487a4a7786a64342505c3e7012d1f2633682588cdf113422f4371a1da21d44e190c10cde10b40f48a3115862b2419d8abb0bce39b4097814b06e20fc4871437194ee28c4505821f08461bac1b887c921f61ed434b82dc9d7f112475f4abb815602d47678abaa18321d487b90c12203176486150ff8076024a87ec42f210143ee2178732a1f319d450650f78bb6430a87ac42907da118a879c06904ad43c67f184b907790dc6211821f07ae0dc2877c643047143b643a820d107724ac41e883b0fbe24b2875c6e720f543a621484628f1f1e3c18850e780da095a859c21f06d642cc16e47c18c8608da3c7c78f0f8143962ea909aa1c7113423150e186861192199c2bf06660b6a86fc43b0e651b8628c86e0a1bb1a5c39950b38f8e1eca4e6c4f90a25095612a8f728d1b111c34649c3a16621d64e1887390ea21cc4e687df139d436e1f2845ea1b30d1404b50d787da025a863c5d9087217cc22987330e7e1d0434f90c6a1ab198c33e50d38ea614fa404c64109391d5e3ab8808a1a3110c2f681730e1207ec1d087d10f15433e322849aa19b19a412c50cb8be6425a864c5db1cd942ce859820b12e62a8c06190b4a18f199423450c584ce373a861c5f30c0142fe3c28808a16f0bdc321823aa16710ac85f90b7217e42cc860c20b130542ce21590b31e9542fe3378ac9089a10ac23290bd9d86179c1778732a177089c1c5509f88560d0484f50b98ac2168285bc5d90e661aa485a508d8c1e423285ac5530c0942ce0e6880f0bb639b4215844d0be60b8439f84630dce04941ba83af06bd42c63df87d2a15f0e1435950ad8bea3a2a855c66b09651b8637086fea15304c40ee50a7883a0be2852c5610b01428e22f90a188320be22d8c5b10a253f6e22685f30e7e3e9c3328fdaa13f11242324faf8bb63eba84ec5c10c01426e2f88600a13304dc0f050978baa180284ac7f70f05424e33584b6a123191c11b508f8ed61dd2846c61d0d5539de22383df1ced422e0238234a113093419350878c7a08da407c5db101d42162ed81eaa10701bc25a5081888e0f9c2314ff18ed21e32196c44f1fe20cb2018c635006141fe0d98f70905b138441641e3808205840e681e30b953a060338e80a0fb196412342ed864a3e74076845305d941ee092835e9f3b01a47ce50758c5a00b43ad87590f2a3a143fc82232042108c15f9074a0f3014c03f50758c9e01548109075049141de3dd8310a0eb0d4c220840d86221efc206507380820322838c4590bf61cfa837c5f30e7d41b60358fc68c6315bc3184d3980d234e2835c6171fb541a60218238a0cf137477950558c924152832c6e306bd40c6324804b2061418e0238647070e08ea830c0450931417e316803088ef1924025849e8143))) (q (ReplayFast.packedGroup 6 0x17fc5b78b0501063b1407f8b26903714c4438881a90f7074c0e7831901c521c620d841508ce118a40dc063042e07440e681d3039e240c40d80890049217e23381d3039e217c73e8b2a90bf14c42338505039a074c0788b110072202617780c48a0b14c4233850500be20245bc80fd16552026282806300be00242988809044203fc07e88578d1a2dfa404cb2704d62ca23f6c64305ea08e2282c0330072098428285310836119c20a845f03a2074c42b8025042e1fb4404809290af14c420d8467082a117c40dc1cd039e21c2404c1d1039a17142df81d3039e13a42ff8683004a202443e45a38cc6206a298c5a30a622d14331881b0a622d14031846704c22d1c0198505200114c62338b4904c209ac1328530909b2d841328b728b5316a413f827316ad16a65ad826916d1168e233826116922d5413f82850a632d0c5868b4688cf09842e285c7039e2c1c0db84670a62085c3458eed0b4616a442684b910960dc45a8484d842e07440e681d3039e022445280251f7a0f9c4388b509013082c42b468d8a463cfa2d4c41f0836073c331825b202e206c1108f3d065514c658381b704c217142e385310b5218dc2708baf105916a6233853108ea22142d44683839a073c42f820b10f5136e26d80928a63119c7628467160e098429886850112229480a453188ce2c1c1308531011216a44cd8505006516a65758b5e8a6314c423381d103a6073c1b8884b0d1a3bec2d44467960e09840e7808300c61a0c298846706e114c6130884d14b62c345a1446784c22c1c041805f00c601943418009037216fc2e38531109616a440484670b091a0e31b90170d06106c2e287428a0b0bd42824b0d807a266a585c6370d5d2c1e2e285bf0c022d44582c1cd039e3d222d4cb050b52296c07f8b3504d22c9a582cdbd164a03fc5a14aeb975209a45b84a5b968a09a45aa45a996de09a45d2452f8b8a05942e385a90836107c1938b7f16522df45b38b87171214bc185858d14b51fb63f68b8315d62d9a574c6650d7d266e17590ee914f191c82b489f883e10540e681d3018e032c02182f8913b0104062488f83a2074c10b80710049222601c80c6910f0c74074488583a2074c7e4485196fe2e9c32a8b6e8a631a34032884a8a5f14c42978ba0909b2d1c5aa826f16890b3e31b86808443088401982cf161e040c0788af300be2ca2167c10f021203f4574805f160908860198b47161203cc0828b2300be2bb2019c89f00660b3c04681cd039e2e144818b50806722740198109113a00cc0798220806300dc31a9051006108867628b2280672c2444e81cf06e200cc110888e806700cc44f8b170d1a0b3c20f841b10a20cac19480ed10992146019889f162e1a34167841f08363b147e38327109b0a6c5898b1b09822c52425cb93175213045ce468d8c8200fc27288a6859f444c44e841f082a1a3410a821705ee1fb4442884b059e3b1410b8b0d0836446458283051111212e0e6884b042a02c4585468d913e2274346803d16a221340848b0a909b227c3468415083e00f417b884d16a2221c01d889d10a20b3c583485196a2213420a841f113e1a3401e82f7113a07344288b18911f03f45824887839a073c4cd820b129521461678fac909b227c346803d224a227413d8b0b1686042444e468da24a444c44f889d03a207340e981cf004a1844426828504f609bc04788510d1a21c642b820b10e11a36452841508363ac4346823b1f7a1fb2428c8a516862d145a4823b07c63ef2426c611109a08ec44f841b111e023a426c1cf10d20734426841f082a0bdc44380b110a144968898b1b113a3b140798b34a2272c5c44f905f89d21a12828cecb0905279e05989e68a0b00f42825001968609dc5a44eed83a2074c239803f00492c5e58b889d1d8a3bb40808b049ddb3bb458b4b9f883e106c5cf4fc9842a00f40124b17962e22740848b4e911f3ac4447488783a2074c442888700493eb60eb894a9ddb043444e4e758cc619fa6bacec516712d2e1b88b4a975f1a0c2d14b9f865208825cbc029005e2c4a5c2c415083611925bacb9d09862e4a5b6c04722252d8e0088626966f106c39f4af99d8a0c9a57bc4bd1f8e2bdc2678b9295ef2be42608af695f72bec26784d117212bee57d84cb15ed2c0e3928b0281db107c20d81d3039e03b47768392913f227c762889d01f20414582489f913a227c5744b1d84f6417a580c0490e052bae1348b5895cf2dec5bf895d8c82229a45dc6890e8122765878b471d8a2272455c62b0c5a2dec0258b58915308c417b48a78a3e126a452c1d103a63f2244ec0f1165121b60e78371168d00ce5c08033163a03cc7628b36806700cc20a841f05fa17242df8b1910da00fc01d852d17260b4c285889d01e63b1458f489d839a25740eb8b5090db21b444e489f9d8a03cc575489d96320424576486d820a4492435cec51669214e597885316d9216e0e981cf10a70c94076485184162c223ffc66304b500ce01985098b8a106c3a0422183a6073c0764033882a107c17e85c903a216fc0e981cf00662e14587885116b20b54284852b0a5a11cc01282170c3621ac5b3885304c21ffc1108b7d0f26196402e8e85048e0c0c07688a901b62ca2429c21716ce186c309888504d241445c1450996b20b540e881d310da14242858b7f16f611cc01282170c26) (q (ReplayFast.packedGroup 6 0x2e848228b388a6b016c07680570f263a1432a885102022c9a076cb9102022cb202dcdbd02022c9202bc0370c6a3c7a015cbab0056015c25e85350e9e3a5c11040578442016c0768bab022603e43468b3100d63b12015c05b00561934110402b805603b402b81131735071620f841b1e31015e02b8ec50d1603b202bc0ed00d61a2a015c05700522c645d5802b00b6015c0e2802d01da199c5d5805b0b5307340e982f501890716016802f039a074c0e28b9716ba148c419405780b62eac110868d00ae088407685a90d16073c3acc0691e7916a620f841b039e0ca4074868a80af08840768bab005618dc34485a90d561ab429182f50cce2eac291865d0d121afc1818057064a1a2e089868a80af2eac291850300ae03fc0898b6f10e241f43cf90528ccf044c6de45a99756088402d81cd03a6031c35480c48353006479940ed975603b40d444ad81fe2eac0e681d3018e031428182cd05ea2d6431a848389063b2c78f40ed8a6a03b403984ed04422eac02d84ac8a6b2eac02d84ab8d1a08820d4c05b01da2df40d4886c838b138c4ae41a9897a130c2638ae681db03b40358b2900b62eac0778b0f01f6215a02dc05b170103b60158bab01da12ac5bf405b801200cc0218045004e00ac07f841f083616a43ad86630cce1f643f2832b04b60a643f380570fd614d40d481c500fe1e6c3ac87e900b514d60048033008214d23f5c0f916551e6e29981a91f361e6a3f3c0f9165d1f960048033039e3cf23ecc009006601145ba466780561d6c331800900662eac31b86890ccd1d6e3ec800900662eac01586370eb600245cf80f9164d1f66004802b175608fc3ec8b9f01f22cca3ecc009006618dc3adc6890cba199e3338689001e004420a85bf10111d3e3a784c3099a2e6a3a7cb8f098e2e42333c6ab01821ab22d4c02b00123bd40898ba28a6718d482140ed8cc218dc26e867c805701cc5d58221005612f474b86670a6613242678afb171e19340048af701da0712299c02b04422eac25e8e970cce2e542668ba50d1a00242d4402b805614cc5c145a981f221aa299c10f16a912b62938f3e838b03e4596402b805607141108bab095a0024035868d0e9d12b629981c5095a2eac20f841b15f216a2256c4ad170119363468baa895b03e436584ac8a67071429980711d8a2ca407b8b468a67193403880f90a651936038885b0c991d3e5bf868b81f22cc2326cb3301f22e0229acb3b01f22c7a299cec5095a1b2c59444ad8b9217142df85c71ae900ae0158009022612ae07d8eea805700ac11084ab175607340e98113018a14d4765874e89573cfc110402b838a11d41108073175607340e98027005e00b4015888f0956149c25644ab96ba2cf432187ed05ea08f41c082b8838b08840398bab039e14cc0e284ab004e00bc016868b0a861d6c293864c8eb707340e980cd05ea2d742798e968d172eac0e681d310e212b606682f516bd12ae07f8bab039a074c2568113018e1a34062868b059a0bd43f384ab1b791a2e281868b10e119362778b4a895b2eac07f8009008219343ec8503095a1f8c345811310e119360218041001203fc16684ad0f2a1fe40878b42895b1f940e881cf0eb61fac03f80f9021e06645a6864d095a162c762818f163e067459047e583a6073c02b805500a2214a3ecc1cd019507160e28b7c8e9f140c291852716fe3c5c5bd453581fe2eac16682f50ff22d620e2c057175607340e9884d01fe2eac0e681d3038a031c34680c50a06149c5bf82cd05ea2dec78b8b590fce12ae3a787f8838b193457280ab01fe07140e68045008622ac5bd8b590a6a032c16687f90f261e6c3f487e5095612b424184f90bd615143ec4535808a2dec455864d1756140c291848316fe1f843f48549095514ce1108bab10362df45c380570a6a009c2994535970e1a343648b7e8a67193457280ab01fe2eac0e281cd008a010c5bd8b590d922dfc29180cb059a1fe43c9879b0fd21f9425584ad0a6a14cc3ec481b975617242e285bf0b8e03e408986cb16722e9c40d868c90e3148c2938b90909b009c017802d16f62d64293883385ea033240dc0091d89202623485c5166d1a2e315848280b72c9402d8b648ccf2e0c2678b7a8b531a2433386be81ff2eac2d482610d1603fc404881b17060a045ac481b850e09e45b040ff8d1603fc130822115e62bfc3f6827b15dd202611087ed80861fb22d4cbab0b521a2e31b82610b8a106c7df90170e8516a65d580ff04c220242d4864305d6448c345881b16062bfa40dcba904ea2dc2345cbab0b520984404899b0012171420d868b10661d0a2d4c5a901fe2bf22d4c0ff08ce2134438800900d2206c07785a9163521c607f8467109a073443d881b01de03ec58d8ba510bf0bbc29180ca909b0a045af480981fe2bf45d4828917150b3e1678aff15e209cc57a45a9839a074c40444678b52119c57f481b966a0a0459245318cd20c6c7da42cf859e14c22d4c5a916e6099c5b045a984ea0a045ab4531971a09d45b4446795e209a457742cf851209c45b940ff84c2073c29880ff06e2119c167821700c63bb4770884a8a0b060c0de42cf8cc60b3a233c0ff10be09842828b0d08ce16a4342884c81ff217c1308505161a14c423385c50b7e206c2d4884d09d217fc43882651b7a2c140418ec501fe2c92438c5bf0b8a) (ReplayFast.packedGroup 6 0x3dce03b8a129ebf115474a40bf817e0bda7a2c16b07413b363e48ecd04ae01b42d24f358a8e046a799c0d70bde1d6a78cc03b071120862fd845910413c5e49d8a6513c225745504f1186ae048c1c44ba5974a2a82747c5fb019e41c41018e7f0d6a1c140b280d11d1d3bee06790050d6a034418847438e261d0a77ac38305f13bb60748b1715fd3bae21a851a9dc305f40de4bc9979214b2659c6bd19652d5635e86bb16a93b6634b82da91770e3c1c68643082e22ec3574ec58a922b725b4cb69136516ce2a48af901ae1dfa1cdc78701aa0e6c2d981f89d2f3a842344e3f8d7a1aec2344e1f845a0e2270ec4570d7a0ca46bac66d15e133462aa8acb1aed32ae2aa8d76979302ac0ef4bc78a9204625d7c0d718952eae7a28667174f053c1c44b8194ca27845d280d517012e9650e824114c92e862dd85a0827b017c03381ba82770b1c2104001827a000409d4b9f84362d625cecb4706452e6e1628420873707243c387b907361f5a5ccc05f01252e5e4a380d512c52e5622c80d120092e4e2188421071208c479d477f8efe1e325c8c0e9195d2e3e0e181bd00c2024a5c6c23f060203441874b8b888a07e21d3c1d106ae3a52186c30d08120e9a5b0c0e116c12e26118814f071d2e1e66990f31b912e16159806305752e0e06b8aac94b703542228a5a970332c48798d5a96ff1ed43c14b7d81a20c025bdc96f08062a5a5bcc2311e812dde73f809d16292dd62fd8e8a96e739fc0518b1496e31be41c64b6f8046063a5b5c01f01c92086410806920092da635c89d496cf182c7ea4b658a92046a5b0c0df00492d7e51d80d713592d7645688af0c4d2d661ab802496af284c06b89a696ab10c474a8eaf06b2189a3c7cd8d088a1e3a1cdc30d073607ca5a8c7f7139a2ab2573c71115cd2d3622b87110e1a0b225a5cd8f1b7a09a46af4b41995a32ac1348cb8967b39b483981ea85933abc164842095332a6406b89be96772a6406c8a4a967301a47de4b3794a2281c19a8caf140e294454790f3166b090419a8d589667127c27a4aff995632e41408269178a2bfc6564b319e223d7c7514b2f820e3182596c4571db12cae1ac8420965326442018ace964f183c3058716964b27cc5098d8d134d2c86101904f1cfd2c7e2108eaf058a189a58dc0e916352bd62188af4963732bc58bcb1714ba035c4d94b19941e100c4ab4b1781aa03644ea4b15840639fc03380e686e710c41b9904696273a1c1114b118dca189a587c5230aa92c3602f8300960f2f9457f8d58960b2ab42a48aa90aaa02cc6b582ef18c92c0e27a8ff709d52bfe031825695f7028c1654af981ae17bc0fc4af7a0e22ba40674af585f22bce1b9842095e317ec22c874295df1af43134aeb86e60bfa573c70d0c4d27362a289cc8d2b0b1434a4ae5876a080a52dc5ed03f1266e0688e7e92bb03540b581f29157114421048a582e617b40fb437986f20bfa447c22705750bb603482ec9037202440d41f58bda07d2442c439217921ee21290a8805300a483c43ab886242ea0e5c129075504860e58120849f0cfc1274871884e1fe2436c05d20f921ae21790e28c6300d4318485b80c241fa42bc44b1991214e70f871b0e463872102c1cf040918ae21681e8847b190c11e437b86f618aa2bfc6450afd2146025902a897310bc826407180e212e2426c04b1f0120ce2268d691fda1cfa40dc5fb019e41c474586650e2d20262258e2e849f115c35e824f1d791fe62e991208fd717d430047e990623a5c17b425184a2017c15a47e7849a3dca3f2c5f31f191f662e888748807174c201479f864a033a3cdc44307a605ac0f9878d0f161efc3e88e8e8b27164c0fb475b83f23fc408d474f8bda05b40fb468d8676209a345c44f21111a0e0bd84510775199e20e8411044e0be232cc431214e0e2a292c54d0231146e3548748880702cc0ef430188b207fa17ac063060108f602182f504790e9628d85250b950e8e1d28403074519362f5855b1c7e1642315c12520c916a602a90208aff01242bf45358a6a16a41438275199916a666c826d19a114d65e48bcb04de2f4a297cbc904c62f1a256ccc5199a099c5e544ab99de1c9467641c58c7e3e8a076c0091de1016632f8742805700ac02c8afc80b70fc4158405980b200cc0e78f3d00b200cc3268bab0b52071425e8f3f0a4e12b40e981cd018a0b34281868d01fe03b4241805a80b3071425e864d17560194031805f044212ac79f85a90a4e016459f41c5844219345d581cd03a61a3406285a91d2e0b340e288a5009e0194031805f00c22cfc02c884b0cba197c29a852f168101660e981cd018a0b3479f8503175616a407f84ad090601620e2cbab0c9a074c74b868d03a217142df8659038a18ac23a80250bfe1a0c5a8462b9e7e2eac0e981cd018a0b3428185a901fe212c256862b16c22e54241c635090507163268f3f1756074c0e680c50d420b342d4868d009e0194031805f1096071429a84ac8cb32eac3268f3f03a6073406286a70cf9172631a80370b9119360048039006501665c78b9116d60164596462b839a074c0638503018a0b34326862b09063b1402d464d9d8a03b2241c037090512b65ac8b7b006e12b22e4c63106d240da2e3c65900ba3a1479a82468a6b03fc2e38bab039a074c06282f50a69171e2e485c50b7e171c5bb8b99174e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c3c087f7100e144c2da857480eb1e9c034822708620c8c28d807481a7114c1aa86f322222b9c7c040758f4e1bd437481a90ab2249c4bc8ab117262aa452885d120a602cc3c187810ed21fdc4038e9d0aea15dc2da855d0abe11fc240847d156a235c469854d066e144c08e81190d3201d406a80d301b227243a6910d0fde182454784a90ce21adc38382430cb51566034822703521e9c1f788d911aa25e42ac8ea907560e3c5548359025e054c2a685d30166414c55887830fee22a434b86a50d3e1444313847d1546023433c82b7057619b41778c7118c61c8c63448a98f4e15642e7c4310e5d15660d4897911aa236403487a70ab21a7c888824f03521e9c3548a51066e2c122acc5591dd61e9a2d1c7090b27156c2f685928ab301a42ac833f035225e455480b30f4e153437a8ab10ba2294419b85a3025e414c3c18769207604622d1c1a900d20fbc528833712f22aa4059854d044e10c41c4841706aa2a3c22085a3139217ec59045a381aa04643b1878703e605940de455987de089c2188baa86470b0419f82f880d306a43d380690b9e0c8c45486a905d60bbc5038979155219d42a680b318ba3194634855909d2168c5d9826718bd0c8e21890ed070a0c8a5c9c927172625e2454c8a900d21e9c2188eed0e5d3bd62218f109ddb10c41bb84571d2a16fc3994e719ce2047245bd08f03610a0e2e88282915306a41a685cf916e22a403481a90b9e1a5c01590108b9f22dc16088a900d206a43d385cf089e0fea747c33d140d366e876838522112fd680680391f192e764938b9d12f122de0d488b71ad92e761c286f519f22e4e0998ab0915306a43d38ac9140e25e445486a9067a2c12454c1a900d20f8c59b88a90f4d2cde528903b166d2cd659a8daf218a305a5a4c0d102312cd65fa82750502366a454c2c11de90c8e2f38ec305de1cd2034c06903521e9c5038323151e0f444544af588861d6a454c4310a363342191ca0708620c8c2df90dd01fd01a60d4834d00d10a0e09981dc84b309a46ad4069835201a457a825911522cd41918b9d16922bb41418a0691530b04454805f00c60c9a12ccaf500d206a446c88d504b22cd60d48a8f140e0f4419e8d6495eb115c034425986aa2e4c12ac17f04a901a612c806892bb41c406785fb0cca3a5a465ca0707b6249a12cc1a9116e359412c845114a2272406a8b9084b322dc5038a51151e096459a48b7940e0cd452841a983520fac86c41a9a13e06a22e7c43115ea0be42df83830e6906a60d489f320ca0f7c4fe844107da242c1e387a708623c3c28d8a15141e173c45b832f08b622144ab81330166076c3be87870f721f3c4ae8e8f134d22de2188f4a835341941ef907d08b61f243d3906520fa415c22d83df07da10c40d4869705c603fc2108eaf06b20ddc39885b91066004400c88b6835341941f683df20fa116c77687a720ae10c439790fb0dde0ddc2dc85bf17361cfc75786650c4e06a400888b7916e232c421808f20893bb6832907d08b61e9c82b8d2d07be35a406785c506e63bb25facbf504d2300283ec44d10461e9a83cc1331d393bd62188ef50e5d41ce2188231017d3f2621882311f91419643587a6a0af10c437986a50e5d414e05981daa09f030c5544f118efa1e1c788504d85060a1c1368dd4a07703645564f198bee441a5b2c0d716c93c4657c8aac915310c480688a8970f130461848a99152023a586c35507752c1e0308b0c85bb080c0338e7e820f2f2c627810719a903d65e58bb901ea304a12dc0610319020679280590cfd01a6040843108be294446c8a07066a35945a3825906aa108458383bf0cda096c03482dd195e03544e44b079aca09641aa806d04b6198c6b7827f0512353c5f2823120763c6212cc23f04b22c1c33182891add0206218845f14a2235446c8b87044e0ac41598081151e0d541de83bb07560e2432f8f1100c21b7c31c803b004a189c0e98b9a810310c422f8a510102249c1e983371ac92cc601c8090810310c422f8a51170e089c15982b101020234551904d13922cc406a8337195d41367178ab5105a2ab42518d88970f10c422f88d9140e0cd459a8d65168e3564547827106aa0eec5f280611e3205dc5c3481d80be038c005881ca08f080c73f866500ce40aa822c07704822f8a696c67f1e4a197c39e43cf879e05ac6968be71f3201840475043a08609f41388d4ca0872f8c1328be0a06f0d5c210502b9f6a3d4a78cc43100c23c64047502184fe353278cc2311e31400635a87409f4715245564f1780c2064a5c0c3d3124d1e9e55c8b8107da0fac1ef893b143a01dc3d38fa308923c5a7d1cab917020fb41f583df0f4e3e8a7e4c03905ed3e8e21884649e2f29945d28335160d1e9e50e893b00ee2a841e3832f0682116c5328ba5088219d414587a70f0e1ee43e78e8f1e2d2e0655c84311702111c2314b9386460e9c0e9802b0442009434b80c1113d2e1e21884211726053c79d4b819f463f244f08b81157234ac5c34659846619625c3caa1143a29945d280d5066a0f445c34b819f922a847d18a1d15720d041e88b808f9343343e4873c9fef20143ba4ff180c640727e4cfc915713fb60318fbc9f93112c21884629f5b0d1473c4fa3a1b22ae27cdcc85182a03bc66b46c19c1238143608e069f1b004c0634f8184a60ef25aac45716a9) (q (ReplayFast.packedGroup 6 0xf3c3d38ec3048622a40038b3706ee112421a86f307d61bd459086ef0b4e108418b809f114a1fbc3c680b10ed226344558b64964301a400383cf1d86112421a90fb0e9216fc45a842118d60c5c558c6c318d922a61e78007089210d423247a7879e2cdc6cd8069079e10d406585e30e620f3c03480cb0bc61bd459b83eb1152001c04f80ab089210d4379873308ca34b442f87a717da1b645f446f5879e01a45648ab1164228b44e48979151e02c45a383ef18c61bd43938c6e968f01a451680b107060d3c6304ab180d202ac59087d993922a3c5838b468deb01a451683cf0dea2ac477a87d8866304ec1984aef8d762bba5c0c555159637ba5a8c1cd086a1154498ceaf0ec124160348b0701562d1a3d3c7a7126206244828077134d227660986d9182d2266004815a8eb3339c64c80ef18710cae45a832a86632274198432b8aaa2b2c641432986561d6419448978026002406445a78d2e171407f85090e7e225c44c85a695ab11242dc85bf1fbe35a255fc01f00220312083c107018a074c21048d7845a2e9a338c6711e790bd601c82f48c5b235c08c43cf95720f3c003842908bf401c22a845f08c9149e2a4854f157d117e18e80ce87a32e0454743cf957210a400384490c5a27840348aa1079e0fb41f581710a4e2c1456e43cf9542001c224842900d2291422f832f068628741e783d116a2409456a86b10d3635f25a8caa113c201a42408b1383122b721e7ca1d1542278449d8171079d232e1a788cb1ac92bd6214862d87be118a2d4c5a90c5a00b458947ef80d20fac04f83ed0fde2bd2452c443220e17dc4524b4783122ab259bc0070852402a590c007089243d2498cf7312612b6631b8d2c914b0b2c4528ad895eb26b45158ee715ea28ea583c33b14590e0e1c18a2c960b17bc57ac0d70a922bd230ac61d0c2a1c5a46bc763104e1ff473d46b789123b5a293ca45067228721c1c339140d0d1e07291188313035c2a4877f059506160c4818500490b2e2218af8820f107416380c50082387a04fc33d067627aa03ac32b064e00be3348fbc800f001c5838d9b160e10d4034800700ea00bc1ef83e1068e2d1c1f1835508a6108404f8c61116a178c08387350d3a2bec1658caf0016004c077808f17c9041e034800700ea00bc1ef83e1068e2c1c1f18b9c813f01a40038075005e0f7c1f08347160e10d41aa8b4708a6108435b80ca805f01a4583802f1d86001c03a8b050696318445a85e3086a1cc458280690696001c03a8107160e00bc7618b9c805f01a40038075160a0d2c5a38b07086a00bc2f390ed070a0dd439a809f0842116458d402f800e2c140838069160e0fec130834b00ea032c46b8be50bc6140c21a83610e921cc429385230706359c6b58d4f005e18d426690510445235e0348007160a0d2c03a88d6960f2c1455c45dd8bba3be2582c429089a01a400383eb069211924f9cbed17c609a45f0490f8012039a46bc0391efa401c58d48d3889a3eda45dc0cb18c222d633c895f016628da459c0a320b922ae47f807712ad05c60b8893a9153403401c801301891fbe487807713d51e9e48f807713f9041e003806907de0d1c59b407580ea0fac04d40f581ea041c07780fb19051d862f381cd21be257434480ce8d33178c3a4869d12b919e60588f668cb72c1c048455f8f16144e3bb81ac8663194c8348388800f001c21981cd0abe179c86f833108b2033c757868912b90cc619880690136294451689c9057e144a329c3890c8e0e322afc3311571144e06a8609155914461aa88aa8137026c528447f8e423382198c0070866438a117c6b9147505c603b8a1c8243027c2104007800e25e4435867881bb00ec0ad409b866228b2003c09b000e19e421a865b1e1e1cbc39886970bc6157c34c409b800e2942028c5491475001e0348007066e19e421a865b1e1e1cbc39886970b7217342f1855f146e1534059844d1ad222ec23086890ca604bc1a486af20a608bc3c1838b0ed20d5408c811d01aa01cc4d68821056d001e0348a21067602c421388b5116619e421a865b06c23c3c397873114c21a5c2e685e30fb2295c3be87830a9a1da43da87f70d1a144c08e851105b60b644e685b501360144016847f081208741c7838b025e105c1aa846114960d2413082230f261d8400380dd02e204822afc42701620cc415f855f16fe0b6a3a6c60913191c8e033818c8e0f198c76e46a980be023a32dc65b12f2196c33c86a90d311ade04f87488d53294419b8a510dea2ac42e8903b1f46209a34cc069145919e632d8ab88ce300247be466d86221ee42ac465b8852438a304c6b90f1d173e22287870f7207e418885e9200115de2a288268abf109c3ec8b288abb2c5c5e38a5c8ab31d8c7628118895309fc6e74481948a02c44cc42ef98062fcc13f8c08848726b4058894680eb01d4198833513d501d64f98339144101a63d3807500d244220d4c0bb05de2e14012406980ea030c3d3807509021e9c03a81cd00d206a446c88d504860d5421880d308a62e6a121c1a9155215341218927151e0f4c65540598cba0162240c38521d9090e3d38ac900eb06a44bc87a704861a5c03a8ea90352156455485d3016612048298f0f172512065a8878284871e9c2e78075835225e43d380750d521a5c37a86e90ab206a45588b931552174482980b30a9a) (ReplayFast.packedGroup 6 0x41c21b1c1cf049a359419986830bf6033c838821b08223a8471f409f813e0cbc02982db9e1627240588427156a2ab411f85ed0a9216cc3468119080a16b43b187650ffa1ec429f86c305b50cce1ec8926847f2e0c4e441f581ae07d204fc0290137033c18e900680a700a42ac842f0136014c4ab409b813600a42ac842f00a6269c0588427013e08fc2028a1301ae152434681190b9a1d9487d87b11db108fe0148559085e026c029809f134e02c42d98a1283f3174c4e6409b8ab200a404d81f9045f112421790e083f302c42138a0f1632174c34d87830fee2734509409b885e073c2248eaf0d31014e22490e08053156404d8a21047e26b406a833700a2257c014834b172101460038a2712be109445a8a37080615347394029845e10bc19b844501aa001c5138425038e22b445785e30e921cc434b86a30dd20e743c4878d0ed61f143b487bf0ea620940ee8311061e28fc204840b0dda20cc51d80511dce17dc2d98b650a8214fc36e882b1482014c25185ad06da21ec83a802881370ccc528833312f208fc199809b000e2724537844501aa109c15f890506c61ad43c481f90bd216ac3a0887508a61df41cd8a8e86ef111c86d4333847e0cec3a680b1084e1564217823f000e0ddc4dc8a4701aa0afc22685cf0cda1ebc199437786ee08fc05884270ab210bc52e84050e860b6c3db87550ab929764d980b114b92b9609b8add8dd60dba52ec5b314b90dde11f8b1701620ddc2228b6913aa15243164377962e0afc1b189050f121ad45b48d690bd207e211fc23f06ee28b2564c6b90a7d241615f836320ed08fe1bb823f12f11ed657283f6847f0ddc11f800714dd08fe1bb8a5101620ddc1a5809b047e401c06887b50882281c54783e9124e318409889048f6b0afc058809b06c61d947d1811886c702c43b583630b5e21d211fc3770696026c2ac82bf0162109c0e780cf0d6a2b2422088d5151e1ed420181d9155204c434c8927082205ec3418301047e034418787bb0f620b5c1b28d648f6b2b242208a8f11aa033c35a82bf0162109c0e7877d0f061ee43da82db0d362aa434c84111aca0f64493817b171a1a0a564c0cf0d6a0afc0588ac910ea16bc1b187bb172a0c42564c2bf08b21df43dc8efa94b72e5408c4935826204dc49a43778ab210bc0e7844b1d5e1a6406583768ff30ccc5bf87f894af177c37f47458d2e1a6c3a489888e871a5c34d874914ad19b634b869b0e9229ea1b1c427038e1dac3d8874503b20d8c16b45599572291419d866d13c2120450e87430902266452289e10ab22b24532474396262a8202ec05d1d7221b22acc33b084e0afc06a84450ab21e1c3dc839b14b607e41888aa115c617a435a84470e851d364a38963172e0afc3a6439d9b1a28ea0f9c4430f9e1e1c1ce81f3047e03441934ac987ca22a2336c66d1571144e289878091af0c84459466d943a235c5508999090219b2482c8cb19f119b65228007150e109433683f1127604c41e681d90f021ddc3c18769067606b40b28add060215245a448d787ca266424088a914ca112c5ba8a450676001c5438425127604c41ec81d90f061e043b487b50eee0ccc36a81190bf603441038165035919b633688a914c919b6522833b057e110406790070d6a034433648cb80823df2455ce6f15d122a61a18096914b1e1c59243138c860c4a3f7c63d04751f9e56e80d70a9204643b187650f0e1ec457c840505ad1e9e3d58766862700f411d430f8626101418746f58c7219fc30b86fa8de718f417d45a9962e03a466945a787ae25aa1f0c6631671077621285d1026e07721e7c60b0df50f26094835e8707012c8174331951e0f2453742439d8e0dba0a2c00d002a023a083ca6501aa2782069c4df0b4101a600e800f018d001e1e780d31b3601a41e7843501a6001c121844f06aa073421082c71f623abc08387e7049a1e9c1de90ed028a445c2f3843522122db446c8469004a197c03082b6820f01a41e780d3000e090c56481070706232a12cc2591af5041e227829c81a7090c1e7806901a60f7c1f183e1160e0d3c08385e3086a2e7439841078486034c1f0806907be0d3c58388ba81a7001c12186f50f4e01a41e7843506aa113c08380d30b4e2c22069c3cf086a16a42f187310e921a74198800704861bd41aa87e70de6113c7578421062a034c8038f0b00322dba198c069000e090c37a87a7160e113c1aa83cf086a041c19847a7868639da37ac6f300d2027c59b88ca8b530f3c21a80070486113c0348355020e16a2379c069000e0f3c21a824306aa113c08386f31d7e1f9c46b817f02ee236446a85a7004a2c2409d46f380d2001c1e7843504860d542278107210201a404f834f0663169c63041078de6031408381d306611bce021804107110a7621a8d9b08c5090e00383cf053a2d44121429d800e090c22a83cf086a073c757829d0d3216a60348377916a1bba14ec007048611541e78435039e3abc03486990195090e03483cf06ee3b0c1b0800706061bd412183d1160e169c6318c6107f60a7414882ab0552098462e8c5f18d216a45d946ef8aaa2b2c63245a7945a02c44bc437784862a3c48289c884871e9c59b824300d2001c1e783eb1d8610d4398872f0b72178c45a8c6f0e4a441c80b8c6884871e9c63383cf0f4e3b0c0348243145602c44b7424380d2))) (q (q (ReplayFast.packedGroup 6 0xc5c35e86bb0b8a43ec3988eaf084218fc37186f10dfd03fe21783ad15aa43ec39886970c7e03fc5a644818052001c43088c3108602c416c431b805209841a4800703c210bc36a8311089a12042be873f1f1e1af418d86bb063a171487d8731077a3abc31f86e316ba2bbc43e8861157e230c47480b1043e035c626448180520cf418881e1085e1c4424088af115a2d7c02885e30e921a7423444818e2200a41308349067a001c188844d03c210bc24087410d760c742d3896b118623044dc87bb14fd169e22684810e821aec388800703c210bc01482610daa0c4410f87b1128e26342d380d7198d1ec6014821f000e098436a80b107ae1ec23ddc4690a92035c2e688268f632d6c63b8eaf0196178c74b4481800e0784217802904c21b5422685b921f61cc431f8d2d090225ac2d3821f0cea36ca240c1e10b7243ec21787310c7e11342e28eaf00520cf400383110902230c4dc8a7f15ce152406b869d104e174c53d4481889a00a413081e10b7243ec21787310c7e34b400386d5043e19d41eb8db2862311340f0842f039e41c406785fb10d6401c23282030622235c4e884210f6e103609482d6862326cc45941e183c22ae2116c3ef045a021c15842d78dce0d7a0f0c9bf089a43d4543844d137e27ac87a8999148a120419d820b13c241c406785fb200e1c1435a8e8b040603445508165038e299404d809707e2287440d821f0c1e19d469682371b5d071e1a98425038e0afc2208311081a1eec3de85af0ed61ec43e881e105ae0d941d049eb800e2a1c014833d04c2001c4cc8a450902109410f87e718c23e1c6a747e7948a27443f389e093a3026c1a449bf957226fc7a48007150e3d240148a4509020b6449d49bf9ac211342fd820320e200a413089d108be026c4df809693a300a4130844d0bf6080c8388349012e11944dfc3b51ff926ce1d683b508420c8418048b3875a0ed421088b30601264642f8dbc92f310944bc4989939a3db41b649798ba242623a2c6970e8a1a6c3a4820b13a125be4af820b1359258e4bc820b139125764b7820b137d255e4dc820b12d524d64ab820b134d249e4d9820b12c524664dc820d1231242e485820d134d247e49d820d13c1244e485820f12ad1ede1f590e88f67258c10789128f5725bc107891e87ab060402f81c083e705ac0f942d9843e0cf403b83d505b11e9e1348c3a8eab03543ad46d98bf23e7a36ad0910f821cba16cc6d505b21ecc3db87ab0eaa0a3436c910e8dab1b4436a828d0f4e443a482c89716610f2e3c587d1079523fe2168f5487970d4c1e58f44916b22141a547af87e2025a1bbc44707ca118a014c3770052281a28dc555159635aa204c6e315dd00a63d7802906ee102428d48a5950e27845718a7715410d1e00e8017068d146e0038a6f12f22ae44e48aad047e109421c85ef0a362aa4201877d0f0e1ff4165836d151e1ad42ae44098f5e00a41bb800708111e060e7833f08ae0b043c045599d5e10e447c4409a0e2073c19f84570582236446a8ab9087210842ac869f081121d612683e90d0520ce19b8a508f6b10e455c47af8f6a00a421c87ae905713ec57447dd85ee1a2432186aa8487109412181dc8f6b1ed43ee8b1701d22096565855519691ed61bb897906ee001c3da8a6e8fbb00a428d87ae8d3f1a7c3528ae68fb311640e78eaf104a1cca3e3c01b002a039a3dac3770f5e00a452884250a362aa405984030f061da45ca84048f5f0ddc55c47818ab210821bbc029213e0dda303c697064515662a082c11c3a033c83886bb0dce189c1af87dd0456006c00680c705ed0dde22680290856001c3d7851b06ee15644ab89f9141e10942e980b303be22943be45598856181a1bbc7af0052001c41585cd0bbe0ddc50a895713f2077409b84250f021f1c403855913fa0d4c1e68adc8ab33c2c50c839b8dd63a721bbc82b0bbe10ac28d8007068a08bc0ae8377132225ac4b188ff026a262419b854d0aaa342a1bbc42b089a0d1423083c7045e20ac2ef85cd0a36001c1bb8a470ab229ec48c8a810266076c3c187810ed21ddc0d68165060203442024377885611341a28461078e0ddc117882b0bbe146c212839b126a1e043e387b5149629841a98adc8f6b20ac2ef842b068a08bc49a851b0736113423083c706ee1f643da482b885611340e78eaf21f6209634f895c8fb30d4c220842520e21c143be87830f021f3c3b487c707420dbc0b286e90dd60c0439880d10bbe2b3c05984048f6b10945bd8a970f0602cc2a683370ed22cec08c47af943a3d3c014474d8cca1b7c35f860d0df51d0e3758ae08ddf3b1c43d46ed9d5e108417c85410dce08ac313469994de0f34547466d81ae29fa316c35d0779157619f824d089e3af22acc96b016629ea2a0c62300460d7a292c01b001a031a205c01b018d1026191872f0e6608ac3718a56880b0cdc292439d8872146a1cdc42503ba2ca21b6c4f90a8a14fa121c13704850d8e11480c105f50b6e1a2842b06ed08be2258eb2813f112c029c42b08c900a62ac802900a627ac1178a2c80bb11b402e4053813e014c503409f80a625e404f80b100a61f640298b07019e1ad40588aad0a92401c068862c8313001c4dc818914fd027e04f80cb01621bba04fc5590052014c04f8363160e0b6a1b1c5e3000e29bc2278007160e0d8c1f485fb0f6a) (ReplayFast.packedGroup 6 0x41c22c8029039a0bac21b8eaf0ec22ae2175c10706210a2e1da83f6840f0edc206417b866629ba083d071019e199422c85fb005207342168f69200e0b7404d805107d627441b9902a80a341c42168f6908b217ec10183b5200e033c0e6840d0842235c1a282e11f860792014c0510052041c6ae896320e2033c2fd8459200e080c3328e8b1c5e3e740ba88d911aa081c1458a071d1e39bc38b84890c1e34b40bd832b07ea08c459a417b8052041c4b18459051601446ae88d911aa081c5038e8f0bf63a2c83880cf0cca38bc38b860f1a5a1b7c803820302ea39bc2448b8902f62ae2145c2070052041c46a88d912c6357422c85fb040605d474580cf200e3e7483880511cde12241168ae90f6a1e0212ecf1b1776042460942078052041c4b18d5d08b217ec83880cf013622aa083c02900a211342158463213e11941e3832f068a041c4938f49126a19d484090f512ba255c1a984410482081c12e87d3073e1c14384873f0bee2774105899484bb1eb43df828b01ee0c3a103c029020e014484f892716d21ae4105898c820f00a4028842b089a118c84f8465065e0f1c83880cf0bf6401c10187050d6a03440b283b5020e097487a820684bb1eac3d98241061e42c41d1420780a241c4215844d08c617ec10183b5019e073c84f840d04b9041e215844d08c617ec232834512260ecc50e402980a200a4130810705d63a3c55c839d0a3505ee22c81cf0ab210e41309071019e081c0bd83311b9237cc130826904ea36ac607803d091905ee1ce8439019e41c4130817b0d060c0420e84ed05f2405c24044ed8872123400880430d3e0bf2246d0410476190c3974481966a0bdc165c0391e81081e33284590bf60b2c69c83b9040d0ea6005890e865706dc10142eb820e3d34028425d97362ba20f0c00b001203920b8c03d011d041e0148261000e01440f08107069a0fd41608457157210e41ce855515962d3c2ac8421075a0ea41ae873d1f1e1af435d87310e66120480b832a820f001c028844d0856041c175848d00a2041c16f834108561134014826102e21f2412e9071162e03a45d28cac84bb098422687c9000e097421086e706be003411d860b0c1a1c5c5748fc484bb2e945a2417180a2041c16f81e1068210ac226802904c2001c1f3825d08420eb4838873d162e03a40b88bc5007a2d9c11d425d80a207841a08029039e05c4576881d162e2c8a083c051068211340148261020e0e7407f825d0f920caa1d9c44d0e7e35a4332842b039e080c404881b1e0e1b9c789872e84bb00a4130810701fe01441ce844d04ba1cf47c790fb0a620caa12ec1e10052098408380ff00a20e741a083b30655041e0288341089a00a413084ed04ba041c39e8b1701d2178c57f41078052098412e8051068211343e484ed0b4e041c696865f0c1e183438b85f70bbd038e00d801501c50ebe7508b110b950976028802903c213b41a0842b089a09841f383af0e7e1cf42e28b1701d205c45e2825d1682178e696865d1fa90ebe028802903c213b41a0844d04c20ecc2d381071a5a18ec2f186370b72170c2e283af162e14b441245e3805201441a081e109da09841d985a7020e1134696860d0bbf2ba46b44107820e2d022d3c051068213b4074417184c205c2276c3410856113483880cf0bf6411a246d0fb0e5e16e42ef86471eb21cfa0f0c029000e01440f08ab914de0e741eb8cd08903229c3238b62865715545658b4a83c301440c4c42b21c501460f08051160e06246ae8963145a401c0e79071019e17ec22c88d70cca3a2c71783110656281c38b860f0dce108421a83f5046e29bc198821f1b550cae028818912c60c4480380cf1aba17ec7458f9d08b2080c0ba8e2f05ba41c433288d7039e2c1c0f08e6f0e2e183c31186250dce108421a8699090206dc244832b00862134152848d1da613c42ab448d9e362272195c0510312258c8039071019e357422c85fb040605d473786651d1638bc38b86230c4a12240f08b071f3a0c4430781cf11ae1b9c21084350d3212040db81b50dbe0b7415a867d1da613b4026848d065513b606580450bc613b4291872c89132d84574448186de3c04043804319010dbe15982b1011a19f218dc36706ca3432188c09b06950b2e22c8b3920090626028802904c20d3c0038b0703c222ec2f18a6f02c6353c84887c10e59058e10f8a2c80a30784217844d062201447a4896f10d6119487a908107e21d141e3834912ae03fc4ae86d5126a087c33a83531b8a058c4a3898d01ae332c86888871e3226520b1c20b0162275463d85491321014622681e1085e014423240ff889a10bc69686390c6e1cba028c0ff00520cf4003831103c210bc18d83c702c6257c51389ad145628ec5af842506a60b2c58280510f1201ec2f1876b0f8a28c439881dd0dd228fc868836f09122904097911482c700a4130834901fe001c0f0842f0daa0cf4188844d0312087c5a18eaf09021cf439f83170d7a1aec2dc842121f61cc42a086e302c512060f0842f000e00a413086d506220cf407f8189043e120462e86790e921a8c7df86751aa912060f0842f000e00a413086d50622032c338874910be2cfa18dc86b03c10626003896b14d202c40c440ff889a078421784650052098400381e106920c6c1f380ff090222ba07fc44d085e03fc2be873f1f1e)) (q (ReplayFast.packedGroup 6 0x1dcc3ba87cf0ed60e841ff828280a31bac121402982da157c3a7402780a223fa003c0270052041c07f800700fe3d1a013c02701fe3a3c08380290176114c22b834d062216a40748b1707e6049486f90ed022206e45e540bb804e03fc7478029017a281c06180bb066204fc565855507ea37ba05dc0bd0052052c0618107004e03fc50388d91e8e073421b8eaf1d1e2b2c2aa813f0242053455c823f2212437c8768ec319aa2b6434f9063037206d405d857d05da2cd20a5c029017a009c07f8e8f027e052a0a6c02701fe3a3c55c839d1701052e061851a827f00a405e8885024904861eb8a6e817b00a407f80bd08762ae205ec02701fe0d3c747802902f6281c05e833114de28b410f83f51b5502f608380ff024200a47a381e911b2073475781252212437c8768ec3222e442c31f813f0dfe187438686e30d5e15f421080bd1f6a0c7c012817f0789049607f8ab88243009c07f834f1d1e00a4503817b1a9e058c53740ff820e00a422680ff000e0a7487a891e81ff1134014842d08ca052c2268029085a009c08381cd029a03fc1a0888501862c5c3e48acb0aaa2e9466740ff8052041c216814b0a4e0cbc1e38027069203fc09285b90bee39b4090812f1532169c5ab8b5f01ee19d41a9821f08460a341b587c50f510496226842d039a35a439f831708420b5c00d800d024a39b40f285e5019104860148107004e11340a58527039a10b41fc862b06920f1c452910921da442c1bd8ef708420c5c39e40ff8052041c013844d0296149c216817b07f218ac09085a716ae2d7c33a821f1aaa34b407f86390ab2355a090c029020e009c226814b0a4e0734216814d07f218ac1a48eaf035217dc6b4873f0d761af409086b30ab232fa0d4c5270052009c21681cd020e11340a5814d078e06a433a8cb901fe22920d4c9a7143227e453b89fc82f73e1c84581e4829b03a444383151e523d6c39e414b805210b42268465020e009c29383c707ce052c2268029085a07341978341029a05ec34b87c115b207b418b842106a20eb47c781eb1cda02ac09781a90b4e2d7c5ab8423216506a60d48cb90e3e33020f6c7c107ce10b40e68d69065a16e416381eb167a148c0f685a716be2d5c10f8675200636f20f6c5310353242c48c8f570cea087c665417b80520734083842d089a149c0a5814d0682009c1f390df035205ec18b8421075a3e3c0f580ab143a24ec54382d9148905ee01490df065e10b401381071ad216e40f580ab02f6169c5af8b570846087c3f341a987ce247a0bdccbd0d8632ea0a6c887062a3dd42be414b8a4e0f9c2268029085a1194083802700520d24442891f066504860e683ca804f041c01481cd004e0cbc28e8833160e115c1a38437058210840908007074e089c75190730cce3d1c46c832907de2d5431b81a88243009c28e883308ae00a45838107139204840a5873f0e7a17a42fb86b5151e2ab411f8ab5088605cc0fd878d0ea60db4827414b9066115c0e68b07086e0b042108541049e0cbc1a386e705ae3ca459686bb15de1bb43528ab88243009c197810700520734229812110662c1c1a3843705821574210835d1572442486f863f07ed048621690da804f041c01481210a3a05341e8802700ff052c8768ab8804f00a40e68107024205340bd843b2212437c31f81ed04a614741e8819904c20c841818457068e1cf4204842105820c7c11f83b719be333425e808d0cae2f2c02a82470f461d7403f8027005a44146624321962e0edc0468bcb02232c5c58d8ec302222c3c66a425381d2115c1a383210e7907b6014817b2212437c31f843b0a3a053408381210af60f420bdc51d1571053628e810700522ae421d85e7029a05ec003414d8052147455c910921be18fc22981cd08763abc2f38121020e190c1f48253049a05342be83c11ffe18b4577817f16d61a2a0a6c3e90c7e1c44386836f0dfe08f40a681ec84a700a408381210a3a2ae488490df0c860fa42f3843b01d22c5c1db808d0b8215f43448fb51f66094c15c45c18c7e114c388870d1f6a1bfc3a08cdb029a170436686c703da160c66a8fa519b1190e7a38d6c8af71b7c0f486fe87a33d1c1e880071d490c86190842108131504204451d824200a42168f4a8797179c74b43b388860f2a164c6371d8104860838029076610ec2f38121000e178c0bdce911e8d048601483b32212437c31f843b039a04840bd82c908ae3abc39e831708421b8c1fbc8d915dd0b2645a802882f7048401483b32212437c31f843b0dbe1bfc442834b02f607a422b843b039a0fdc38883ad11b20b220bdc029076610ec090910921be18fc36f86ff03d200a488490df0c7e1b7c37f85e7020e07347a3817b19a243b4761851d0af6148c2e58d770e6e1b346bf412180520ecc88490df087611342318343068a10ec0e683e521da3b0c1bd81208bc711343db45df8d7a1c5a1d9c3b306862ae22d3c66d137113b632386fa87670ecc27683f1157115663a18a8689db00a42768ab887670ecc083891f162e32da298ccb90d8e32f2293c02909db10b4871448d9c2e1c9c72c44899ede3382240c3e507d60d7a206c067031d0ede2ab852719a90ece08380e88747081c21040e381c61c8a199c0e9162e030c41243118662281a083c029020e23fc1758ab8817f08a405f42eb88b2073421d8930820f) (ReplayFast.packedGroup 6 0xa9c11d40198b8a1802008c60508ea154400f80230bb2187c30c86110032106c2e2841500221ccc585873f0a122ba419f867e8033176433c40118032004479f8032803f181423c823d0046187c3088011003e1aac063855309d211cc2b4862f0c46039432bc6570206043c6444657983204245e0462f81e203dc5e0462397aa040c62a40e58032007c07245698032007c6358bef01de041465d8d7101cb039404d80e688e7008c2a984e9002208f400f80c7003211cc31180e501ce026c317856911c918be36b8c608c4708f480388ef10ce239444180b3175d11ce008801f018e11cc311900710ce082c44146238032007c07280e701361b5c6424473803211cc00f8103021203c431780e501ce026c3118c108c5f11cc5e686238a1623922b4c0b310cd155e1a08ec888f3186401186110aa219f223ac69d00450aa62f8859e8047008c88088de847b07342ed86788047008c00c801f012e0aa411e88568553009c00c8011003e430c2ec85db018e039444188e511de219c05980d70416312a05ec0bd0c09009e30285510179008e30284750022188c239802308b602f42788027055240a41f385571f4e41ba11ed0230a2902f62a985d70c121802013c475003200442398ff909e1008e308847500460064008847308f208f427880bd011e0fac1f285690cae06342f8844b0b3e208c7bd8027109218bc10788668c5f36443928d948ad30064311801f0b4e155c0728fa70ad22104464887911ce1a8c10680d7194d15a688088cd0e1215a40b78173106d15a66a08d3701fa32a205ec3c70c460fc41f683e7036e06e42d3862f017a179c2ab8fa70ad221a44468893112a3b3c4454569803218647de8611002208ec23a88f70bc2194c2b48db88ca709ec1318de68bc319c46fd455788ea11e425cc5f10b4108f62ab86190c220064008823d07e20fb41f3889104763ef479183710bea112c19581a8847b1b544698557107a08f444880770c22004411d8652847b186430880190c460fac1f286e3101e176c2168e6d0bc21bec25c8823047a112476e82b48dc7155c42c883d004600441f588bd02b204c431780bd11c21bac68f46d58032004404846c788923c9a35ec5f50d3f176c300462f88e611e43d245e58c5e17922abc4730d8e155c34f86bc8aaf1a7c2398475109612f42a985570bae19e2366c4551c5d1b1e23a86730d3e391a35ec6bd1c5a130472946bd898a12fc71a45e18046004423984790bc2057a351c16b02de21e22f0c5810bc2056234fc4bd0d3b1864308867c8d33133c5c3468388aa080a33cc5f31d4100060eb81a7000119c6706858d1a7519b61cc83070489199e09a813112a919664fb894d0266242232bc1b71e2d194e6218bf904f63052321cd531ada09e45f5462d8c5a190c5f580f9196d190e08780fd17a118b666b8c1501ee35b2018c507006118ae2c190cf0b0918262f985568bcf17642f3405d842601722f4d0550aa211da2f3c42f0e6117961688f1e8a47175429145c18e4a327a147c063007a0a3c04945a993e60a0413a8d4c8a2704cc28982828b4f17d422582028b3710c474a8b9b0d7d15f602f80908af735446ad826717cd089601b82248ab310a419a846084e309c45fe8c2104ca302a138c55904fa09c46d345599b6a099c6eb4541802a2262298c42b214514a634d89ec8a4f175c2944523a13a160228ec431083a2baa28dd11d0b361aaa288c4550bf6401c101817516c1108e22b873c883f1984259440981b6182211bc235046e00243058fbc87ef174c82943f38baa1faa1e8c41f00561a5c20a82fc805b00b46de43cb80de43c21e0c6390cb10ede61484cb18850eb600d815a8743109c517437d81aa2e2a079c0f501f203cc0808bba8227044c0868bb086f7004c00480c4863f0c7c6fe43479f360d1c5e8810518a50dbe76f859e86bb0a041338de0824b049418f811317a10c7e0928ce684bb0974614831f1885058e0b18c4304de301a1a3c0f301f22ef219ac417081e0e2a093c12702b50cce21882f916f20bf2198c4291e6d0cb6051842086532f946b782751ab10c862678e2c862f073c288414d862e053212ec25d1c6a130c723431f898230ca12ec4c9099e389a0bdc6390c7a0e2a0b1c26d050e379a085c16304ba3c6c08581151771058e0bd8162862f413418b826f050a300a18bd04d181209ac60f43118622301c1318bf8862309e41368da285df02cc49f42ed86aa114c1dd4259807e126a0abc2591aa1054e0a98157011d0b662188b1e85af38f472984c918710a763208496851b00ec1c8428988a61c34316425380ca00f40494243816a02c44a2423f807a2e620fdc37d15e507b61aa901283d72c9c3e641e983760e040e041e583ca07ac0f4826905020bba0f5c1e5051209cc17741e997ee09d46ce41e583ca07a4132827d05dd07a66ea8267183d07966d98da504e22fea0d4c1a903ca09a41408c0683cb2fe413a8da2835336fc62182671bcd05fe32286f882f705ec632810517d105ee08681131765058e6b58b2f17c905360a68dc91b9e0a24600414d829a305c1398c0e829b09d41388df28297185c2b5413f9d5e2d64210412581f2040461c41218c2e182c37c411193620cd44d141078ca62dc207fcce1183a03bc64640c3802a00240b040bd8c46184437f40bb816e1a6c3fc407f835a))))) (q (q (q (ReplayFast.packedGroup 6 0x82c43244d988d611c4236846f16a636246c1876f0b6e136440688071b22163c38d85708b23173486144078aa23f82097c5ed0b22204c3c88805039211ac238868b080e23cc46e874f0ae608240978faf10c91646238846d02da1642397c5430c09194e2148f3084df194c13746ad81660df406a83370efd1a2e23784710edd19b66c8857517d518be1e983cd122d189e020840b02b5188619f868a861317d40c28202853b147c14e4047808e1fba007c00f0611186e007878e8c27003c3d6452f801e1e22008c00f00210bf600782fc8513003c1444511801e14421d7c00f075d0616007818488d3003c3ae442d801e1d521fdc00f0e85050e0078142863b003c39e4219801e2062089c00f0e5d01a60078468804b003c3134021801e009200ec52f04da09e4661400f801e087c46d40179e160fea007c00f1e9a0082007c21f11b6087c47c800f0686188430d86bf0a29003e007821f002e218c105887f039e215c00e831d0a2900761a4842b0431003e0078017839a10b410c400f843e188430d8613001e0074431801706860d1435688b1018a02c435f866c802f087c431800f003a226c3178017116203141a480b108922c2408987bc802f087c310861b002e0074215834100d222e42a888eb0d7e039c7b5421588ae0852351c3e51df91a66115832286df16241b7432d84621d820fec06701c6039c0fe832c8d2b135c1c94193801a00240c940cd888603320edc5d103b50e6e09b839a8d03073c7af465589961a6202ac0550ca9086e10d87a88c4b111c35145a38baa42922bac2ad20bd089631a822488e718e47bd401f8c7a007a220c6a10d2910ee26f8ff4861b110418643c18c6e0f02185c4390fb10c262fb87ad0e7d086610c821b0ae90b5622b8420843f440400342158be61d0200cc5bf003103360b985a280b70c2c1848dca806702c40ec4021889a003c10c801704360074010842f0876108401580330d2e1d2406640218fa2016c04b88b105aa10a4216821f00420854422431189ca161a10ac215118a218c098820f08e5087e02d809705aa10b4214802111621f4430986250df6087c3dd83110b0d087e30986250df6003c10a801d018a087a188c09707e2016c00b902d0c0a23e216ac21904361a0421042d3841e340a010c00f004206e40ac421f843e0b541698db0843f31f41688c8a80b71f44232805b012d085e63f8bb904ce31d202dc42d0852016c4588217042a231444d821f062236b202dc613001e0084312805b07ca3ce437d82150fa61f7c3df87e71ae60b446ab47e7842a1fe43f38bfe8ff30b4460d87e7834a21123efcd031a1a043c5ee47d3802e008410a88b1108a231443186eb026223c4239820911f221fc87281930b4d11ce67c82d119ed0bfe23982ff1ba2099c60d426f9b4609bc6df405b842e085402d47d180563abc2168613001e007406286210d5a1f4464488b10162218a3e8c33b11611a060078017003a0734062803285ff09e41318c0c832b065460e81a717b106560ca81a51a1d067e17f819f034a33d217fcbd903362f7a034c6210c26086410a80690d560bfa317c61b0c26085c0078017042a024c34085a98b5227cc6b182671aa9188e31786228f93035c5e347c58bb21faa3e0c5510c0910ee0e6843b1d5d1efe45088390262213a3dec217042a317462f826518c51eee46286eb11e10eee20783ba8227117475740f5810e08a415840f381ea03cc0898bcf020a3142063c0130012031a3dbc45519910d9e1b384028f6b18e43e647b388920d0c73c47b18d6a1452008c42d0bb642140088e6c8f5b1c3c38586268023169c008885685e73a74179874e8f5717cc226873e8f1716145808580840b17d4102455f8bb218020fbc55f03ed1cc621a87308f1317cc2ec873f0f121d02284c5d1026e14222c9c16d0b250bce403878a85cb0b9417984208f53197c37386268f1f022404180248cab09b432a4011813a010400847898cca1ccc34484688f0301ac25a466d956231aa328c5f11ff509ae328826b0cd907b60f687168023004474045118022144216cc01105b11d860088b9e827f004409f4185802206123aec01115dd1d560088b608e8b00445aa474380222b9a0a1c01102851cf600890c68e6f004479d472f80221f7a234c01108d1189e0088626804b0044012401f807a007a396c923041e25ca1dfc03f0931095e80e83bf04ad1c8e53e869b14511c261818efe8dff00ec03081b301211bc65618a7883b704cc0ed42fd80220bf417c809d1dd11bb620e84130711199e0258851207a40ba32cc6670cb11b8e0068f96851300441448aee86530ca43718bed04da358a371c28704de2f8a2c6c58d1b111b562f9873a8d8f114c3a0411b867a01dc08d46a387be3c0a254c4270505120641a848104ee09ec1318dd48903120413284a88d3b113439e4679898a134461244819b9209a46f94075890201d2338c345111d02ee21380ba8cdf0d0436340118022001a30fc4c9184d18661418133116d184621c87328b8b104c337457b8bee16820d6c131035915d622684208ad311143aa439b8ba20e6a284c1dd217e15d223cc0db0f1d106e214841a88eb116471744739b6236a41368bfe88370d541ef838c882b0d541ef844707750d9e1b687fd0ef908f66ca8d7906ce354a072d0430af5008e32b8c6a803f) (q (ReplayFast.packedGroup 6 0x194a184c45106111886160862086630d04198465983321962389c13314d91b6619b833b143d0ae615982b9007a02420c5c18b0e261b622cfc6610b3d1ef64298e608f770b7c1198f5a811f1d843b7808e8f6320c43f482f881f7335c07d8c148c271cfc30987408ce3112c0e7842b08c62ddc33847ad889a003a2b5c1b7036a01342b547a995d2270a021c341058210ac021479d8056088434b889e8f231bac4ed478f81b226923c4c1a31a8d1bce31b86f28b4316ec2dc85a08ddb089c3768ea28eff15843b7876101211dbe01f803b0b051d86030806521711b867d086e08ebb023482a46e18dc2198415c46e185721b84158475b997e35cc07c8bf088173e64063840a8087155c02182f884df09bc6d68dcd04d238123a3c0d50e8d1d566f88e0504e63732205c40b031915fe0e1857f09e1055e0ab875504e640823aacd5504ca358a397c61f0e5d1d3e1a082c1085642dc2ab474b9f162faa3a4c60b20351d1e06b8a5e8e8707443ce473d9e0a187a38dc73d0e36271239ec0d701b226c2397c4311d311ade0a386b68b4b19842d2471b81aa293a370c63d0cf9010e0218f408dbb00fc02481ba8d4332dc0778c6685ab0b0416a46138e161a841af8b9b0c251a86305860f0c1a0d7c78a468f8d1e0294280462f8c5e1a82353cae90e811a8e52f80d713690f1669c83c48d4324741ec8a668d3b3e0c538468b8b7640fa1bcc41d06f10f161aa83c48c3f1a9c35080248b671b8432a861f1c4902fe160833f086e02fa2b5c1810ad515de2fc84551cfe080c0c3842c8ad705e4010453f80d6008223cd0931f3d0ce600a800902bd0afe00391010175071e372812b0ad502ee05d81c7065e2adc29f8a4306721ebc50d405186a60f3402841c7956e14fc52185b3132e02c457185150d6a2b6c2a481c713be082c2f780d70c05071e05d853f14862b8c2d98997156e071c5318abb150a02c43f583f30136175c3598adf01961bac64541c78a2a1ad405882bf0aee071c4ef820b08f22b6a0e3cabb150a1eac38285150d6a169c8568165038e2a7a2d9d0f715c515de06880d5200e277a29fc0bb15c62adc21585150f56427c84084f78c2a2ba20efc42503bd11960308196861f00fc0e1430d818e3cf2117c42b068a08ba120c241061e0c3435a87050d39101e16f82e7084102ee05d832f06762adc7a68a4281772adc00389390aee119405d85b313be15dc2eb851521ee1ad44cb8adb09ee101c56344f78a9217bc06b80790d1619cc3ad87630eca1d9c3b683fd0ffa1dac3f888290a7e135436e84f70b5a11ec34b8bc88c071a3475687c88b6724e42bb85d70bea004442b899701a22b6c2a48603213e15445218ac70d1a1a2c2d685ab0ec61ff43d8853e8aef1cbc55b4465956e11944ef80bb000e14543d5866514c6035422285d712722b6c5748fb50bde16cc2a4868f01561d6c29580790aa22b1a232c0070b6e02ee55b8ad31272001c39780bb08ca277c2ca89970166174c28a86b515b61b5c06b85ef1311119600389390e5e02ec1978ad30bea004422585a705ba265c04b8465016610a42158a851486032c098833918ae1a8c50d40bb95a6001c05d89df0a2a43dc35a871b132d02ee56980070022215c4cb80d10ba602ec84f8adb0aee290a05dca6315a6001c00889970166215c2d380670896073c39e80bb14851cf600387ab127210ac7a68463068a0ed40e58a1b1fde0b8403b8bb28e5f083c10689970022277a38dc0b315b60d9e06b836707fa16ca2e7c7630eca173c3b5840108051ae621881ec8d1701e479a46718a3a166a097c12f0e9519360978746823302cc10581188b6301dc19e8b0486cf17bc1b34595a1ee001a2c7c4eb0cd62c0a238c63700b1046606a81190ec61d943c387db0b620df2219c43308e115ce1f5867083db2cac0f64531868a14c22b8c08d223d14e622a87b7040605d421644718bb64214736804108a20c2404e8cc881b717bc06d446f887214ba06dc6b901b63634772836c87670ecc75a446d8cd63b4c25d806b060104be097800688d704c41ec8e9e85d702740dd813d00720082097c2eb0e5e1c6c28a87ab0d6a1c1429c8571025e0bae175871b022623d2097c46f0bda1a2c2e8871b0ada11ac238846d02261eac382858f101a201409788470ae62aec09b88c688df1cbc38d873d0e36215c068868b08da1cbc23785a702ca19342e8846b08e21eac3828595101a20142b98133026e20fc55d88be8e7b14543d586b50e0a14e443b468b8d161c6e88088dc8d17432c345453988e211b423785eb0a7220442c7468b822623ca2e6c44715e90bae2e686050a060bac2a945cd8be2157c30085d711c516de2eb87ea80b3016433e4591a182440a29ec5d70c01143e25984b50c16002424d450d840205f47cf85610b4219ac1c9450988ae14ba26cc6eb0a110bae1758604861742fc14142eb8aa2150c26c82eb061623b42a888e30a2a1ad42a184d908d611b4237850d0ba602cc28787f50ffa14f406888571101143626c888100222192185c8dd05d717cc235846d08de176408988cf11a221bc1758459019e0c2c42a86b51146174c34d850d0fea1ff44cd853c89b3440426c4571a1ee21720a8c5d702a1136626c88f50be2164430085db0ae11646235846d1b12360c26b860489b317b42c881c9219623cc26c90f70ae3) (ReplayFast.packedGroup 6 0x6147d4403185e212f40e680bf0aba0cfc1268261059a0c0c1ca82fd04a20abc15182fb1e5a1904018810d18ca36f46b58d5f163a193c7438244821b12f40868c611ace353c2838482821b043463340319aaa35bc6c78c6900623612128c2fd07d209342ae833f017e1f74310825104560b2a1fdc2290116094217ec24d017e157419f82fd0de60a2217ec24d067e1574159822b05110bc605f855d067e1f742a9842b0c0a2ae2145cd191ca217246dd42518fce0bea0e6c0bf0aba0cfc0e686f30fb20bec152824d0511073605f855d067e1f7421b842b0822188412681cd04a20a2c396855505e20ad404583fb12050bc60e686210aba02fc19f87dd082209441458555045608a41fd824d05973c2c17e4251897a154a0e6c0bf0aba0cfc3ee8437085618841268251045608a417884bd039a41b441882cb0b650bc6208828b1aba1cb417883fb81be0c22178c24d05e20bf47ca8b3285fb1aec1fd8f29081a1cd2178c24d05970a8c144428b90ea447c0468370839b094411580bf0aba0cfc3ee8437049a07340c383e90511073625e81cc84a302fc2ae833f0fba10dc215824d05660fa44818fa91efe41c20e6c20f039a25f42a38984839b152c2a2897e817f0a2c227843705820734782833f0aba188423480bf1e7a08ac34c863704a10a2e12682fd05e20cfc31082cb05620fa4218842b15721f441458fa906190bf619f855d0c420934160809d018e14947a0888905fa08a43f3cf2d0c6e0ad23eec2c10fba3aaa3efc20b0b2a25ea367c6cf1bed1c3e3878cb28fb717c40a846cf8db61b5c3678e351c6e38e43ecc6371e591f4e3e9894b016a254a3e9c0b113cd1f4622b906e8e7b1cf43e8406b80d640222c6c58d1b2d1e463c889ba8fa3306c66e80f70eb51ef63de86e9102a214c73143b78a424182190c3b70642394c2668e348643134419047c9942e1bac4fd473d821e03f45eb46b79c16043c62346a39d26001a29cc5f50a71173e3928e628b231644003432d858210c4340832d05ed0c8e2188227049e187c191430788620f8c18386b706aa407c12a85ce87a30b041a0842b0aae0f4439e40d98d46036406a89d68f7f0fe404b437b86f62cc2389c33706760cf44f141df9ce6077a0c7c061031d1a3e34785ca896b0d6c380871283ff12d4841806b03fd1c06098813512ed1b7638086dc801f3c6435d800e8f7305f40dd46b787c61ada2fcc19f19f905ee214817a817f10dc05f450d8bf21432356c54d0d590c9619290f28e97174483c41f5841a07d2356c20b0d591bee2b186fa8da7186c74180208d971d0c0b045df81ae2aba1e6c16103a23fa21cdce1905a237ba1a9c353079a0e6a0a7c14f0112070a1d2c80b01d613c2177c6df0bbd00ae34b802b0749090e177824313551ade1aa825509b20c1e0e9830681c3037c070874a8acb159435b46c588ee1b1218fceef1fc904962638e4681f7049407d831e851b00f414646c580920e42360c6c10da61b143658e5c8da739943698e5e864b0c946ba8b388eaf01bc1d1474b89b2070a12bc25708290f3e30b83ce88db1c1c158443d816602c451243a388da4024578438d87d60e3213ac43d039e11640679071200e0e8c7d4426784ce2ffc6e382751b511cd62088fc08e03003400481968747235c1d1426784ce09a41408c0c84cf37b41338c488d3f1a7c380827f04ca37aa380cdc504e6369a34fce211b6a09a46eb43b7876e30e2349d06b16ce1c02312c6650049184e03681c0877710441dd417b87be0d540bd867f1cea197c312416b82d60f4c289439b87361d5c309467184520582309c42515c915be4bc90bf073514be8858f0889b305040a780208483156c26c41878482001c29787b90e6a1a7c00886a521ca44342d388570be2240449b85150f5602cc387870b0b3a18142a9818708be026c2bb84690852025c24883f8830f061c886844b039e2ddc1d487a91f6a3c3430686f9093e15bc21586710c2515be349874b194a15bc64946a58be2157a34fc69f02261a9234fc7350be21a7a39ac7350f73044c497473582261cd487b83f30d491d2e35880cb18b11cd608990f701761a9442b85a701a2059428a87ab0d6a1c1449b89330bd60db44088e9a8d4b241c10589008b9f08c4010452f800e44044944435886a14ba2c2c5d50b0915f60f0857c8483090400340b78ba61a6c05b8871212a2732120d1010481118e21c8508880b10e435286390e690d6e47e8925026e245a08cc5d30231090649d8929125e43dc48080b30482032c358869318d5090649790f7120202cc3d5844d0856427c48a833706b6241c42b85a701a205947a68463080a0d141da8763121a24843dc87cf04810d6e06a83370166173c20240bf839a0b541ad80be8b271df44008e9a85e7164c38c82f289ef17ec22c8b7288070f7c80f43c587fa100a161d07109ee033a119c22708620c5c161845306aa073c5cd823304620fec0c28af1078a0c020f6c66503d90c1e1638306817f02fc2168620883b1074209838c89231244045867b09e10ade12682b6860f113c798430587be0cc20fbc16b07a607da177c0b505dd016e182805b19aa0c1c66744ad895a1402349c69b1221194e34d89ae835b0f640d644ad8d261082182ce011bc60c14675401d803a12b20cac1950e9511ae212846a86f310c41bc4451888e))) (q (ReplayFast.packedGroup 6 0x440425e859500e613d45558117155d13d6880897a822f02cc06b8545022e1d8c3b287870ed60f161e28af889e717c4302860109be2e8225ec595097a13cc003894322021f7a279c4bd000e082c88089ca89df137c30244d58baa18aa269c605000d1346345909a899f16f42b344cd84160cf44a844cb867a0cdc4f744bd836e3ea2242c4bd090900a626980288993135401444c7899e00a203dc07b005113162a780288987133401444c1899600a225fc4c9005112d62638028895b131401444a9898600a2253c4c10051129625f80288947129c0144483894a00a223ec4d100510d6e33b802885cb3bbc172425787be095a0b5c20902d503861f780e0843b08741ad446b87d615621c4c4290711071e2cc81c687f70fec00344458bee1c3a21ac435000d0b9e17387ba860f0c1c70b443d856a0bec21e85290fa6008a21ec33d166910962c68d3088131d741c144018bae0bec2f4852a87a312b42e543a7874e1e3c4ce43a781aa035c4f8437d8be2151a1b8c6b10a521f4c3118c6a80f301e4014436b8d62090c1448c6a86a310f42e1414b82960976014867d09660972193c1bb0ae10c863398028860f1e2461c4305864213d401442f78bb2001a172ced11fca0c9a141c4a3005108760cc84b483ef344c6c081a51845077635986590f92344a0c9c1931e3901f603e8028824b13cc0928028833f13bc0cf802883b3097401441c988fa00a2066c0a50a7d00a601480cd154906b61d3830682e7164c14140cd8052440455140298b2a120c0668029035a00a42ca8483041e00a40b98370835b083c4954029800e00a42fa853d000e00a43e2844b0b9e03342ca8483030e2af42e9887110f628cc53c8fad0a9506462db800682e717d406680338a7a061a014c007022606440b988730b9e001c2ca848303ee109443d81dd02620f642d785d3158a076455e80ab006628cc215802914aa11241a082c10aae088417b821d05ca0d441b587c30f9607243bd846b035a0f442f88eef0a0d00a60c885cf0b2a120c0fb887b03ba2b142d585ad07b204c44398007088a03541be80290f1a2b1c3a98f950a862b2456041f782e629e20c8c0cd107505ce003811302e621cc2e780cd0b2a120c4968ac5050604cc254840107fa28cc0c8846b03ee17bc5604191860a295473b832f08122b020b9c5cd000e1eac28a8665022611ac43980cd0bc643947dc8ef7017606440b98d350e4a34ca2fcc113000d173e00381130b9d046619b81188b9f17e42e7877d0f0e273c56085ef1d6a07d42358f0b158d17e600385b72169173e066892c8ab30d141138558835b001c0668595090624b456381ad02ca05b42d389ce86a7439400341f9816607e2066cabb019a20241b880070d4a439435986f11b2903360038353215a0dc41f3809721fa03341b090cb0f56145435986f10e2236043958d990d0a19f41a18b6686a70334003846b2196044c2ca848301760d4c56240cd9576033487e8a78819b29d42e789b706e2001c23580cd219629ca2e7c00708961f1487a8a788a972834342854b012a01dc5f6451b8ac2146a1acc2c10d020d6439745c98b921c642e745c99cc21c7c73445c78b8e1c643928d248b8f348c38f8d268233153408c45c3816a25a22d9c0b5130e02c451a4571833a061a2b3c5c30c01120e4c08983022625ca18bc2cb062a0c5c0c9446b95122a4c0898a9480db01b40178edf0846439a221ce890c8a08642bc84fb0935095e1aa844704ad100e214840285af3ea40339006814f029c21042bd8dd207ce377846a8393110c0e487d7057a07ca15dc2af0d09049616b8125090630ca158c2bb21aa0ac22aec99f026e24f22aac6eb1325152e33990f88a5314a450844b5896a1c044b3438987d60e222a3cff30c01141e3288207217102d605980b505f9120e2628c4286bb36f41ae87a7180904962688124885b2d9c792440d8b7640e2134cdd904d20432202c5d90809067e20685b30caa19e20cec19f0bf22fac0ce8d30881b16cc20684cd097e30d2206cc2b098e38a2162c5f308320b0416286a720dd038629c87b7010e03820afc5610ace057a1fdc5d90e610fa67db87be86133f6c28a42fd92b6257c089896085e33fb43098fbc8597073c18a903708590a2e07287ff1f11009e003811305e20d0c4da83450596009c008828b14b21ac4065869b19390bc61a1811305960d14197851521ee1ad414589650416297c3a385490bde180a165c3450686044c51140ef8c462fbc63580ef19750a8e2eb85ca851725940588a228513194c4e940118022001a0efc0b30ba615340ef425189d2154a126c5f31ea217fa019c427006507364bd80b31555061613f82731b5104366f68dc704ca388a05fc215157100c61668261049a157419f80bf05e212f4018810d030a073417d82b509ca137c79687490c7e1a2412882890516171c3c987e10d9e015c68286311b810a2e36d8dcc85131c9472642519bce09441458e2884a3171c3c982459c6a015c6df41cd867e1574018824d017e1f741158289039a1cd43868468839b0ed43f28554830b1574126833f017e0612086c55d049a0cfc05f810d030b1bcc3ec82fb054a0a22086c6210aba0cfc05f87dd049a0bc41fd8031021a10dc1608ea30ae23ca40ac410d81be0c242aa4031849a157419f80bf05e20fec310803101be) (q (ReplayFast.packedGroup 6 0x3f408a859500460cbc0ff814a8047039c09e80a501820424087832f001a03a40f08f3d08923ac4411874f046a050c0cf832f0386008c08581bb176a138c07586f5176e2f0c2c382630f91050e073813d001a3cf405280c10212043c753868506422efa073c00d000e1654073832f01d23ca40f084491d62432c0b04023800e0034197810b177e154407481e10892208c758832f0e9e1ac411a8023176a09ec29440e781ce165405280c1022a042407e810f000e0cbc0a1817d03ff0294197819f825a025a0becbb102972f3c2a88f4d0195050e07e810f21fe0416342832117a5039e2ca832f002a002420690d702c1038664d8c91094e325a06fc1210f79030619787af01820cbc7a6871281830cbc0608096819b3ca40b040c1865e3d3400390cb019a0fc4096832f0892208c75886b301be03043e48237210e0ca206fc00d065e2fc43ad8105027a3cf463740cd87e204b42ca832f0892208c758908b019a10343598bf10eb604144658c6e819b001c22490cb01830fc4096832f10463ac432187c8814b0cbc3d74081986e12946204045808a14847a040538fa20bbc10a401f938a082c4ba400d800e17d400684591f522ddc00f81b300a5007e006800708b217d45bb801f0656014e0298beb020a319a029c10f02122ef200fc00d00a60cbc00386d9099602040e790070bea116458a80a50baa172c2b184f716ee3a8c23790ad1042070c73580cd003e13b434381090e51020600680070bea014c19786d9099611645bb90ad104203047358081019b0acc23882fa8103003402984cb000e0cbc36c85950102030473581c309ee17d422c8b771d463ea43ab846f003e102429581090d3a1acc64f40c1a00e17d422c8b15014a16540408fa90eae2ddc0ba81cf0656042c060822b054a17a4278814b0546154a060c4590bea0cac23790ad10420ad417d863708e240640a88af10c2a1aaa040c5f5039e38bc0be820107521f1c207841901020fbc060816103760bac79540c18baa158485c80cd0b9502067178419040205f42fa83d51dc2070401080e7011a029475185070a1a0f32029c00d065e014c3d7871280a7112c1978052801b001c19784551c5e020416082e50a72003411787b701be0814060849101c2067c23781430d661a746ca41438baa050c24785830df6161a0cfc00d0182038419784551c5e020416082e50a7212442fa8151045e021c3db80df215a073c127846f0fa218547bd8501075e175434e86b681830cbc22a8e2f01020b041728539001a08a404385f5040642b412787d1164e3aec38b82b1056a1b9436f81b5052e161412e8553053a0d8a040c00d065e1ebc29c800d0b2a0cbc040822d220209d2040c79f0f6d01b619e833b13c9003622a8e2f215a17d40068081164e1f42006c06d018242b422a8e2f033e44043db80df0a72003430d85f502a208141d18325065e13c419480450092070c1fa832d0d6214a46c9419f840a1154717806d01820e8c15f82f90d0a081422a8e2f00da42b41d187b701be14e419782c11c3a07fc19683591f9201142a9819e83ff1a1406083f50a560124187406d80da427c118406d865e115429c800d0f6e037c2fa82031c5e42b42ca81ff02a2186c84f80cb02160e94036831f08263d2a1d2ceb1210e138c02681b5012d01b606588230d6213c4428806d087907fe22a8e2f065e208c05d853903fe1a1417c82c11a5610ac096852b024a1ec402284950a3e145c20042f9867a0cec34289e906420a0c6c542318b6e165406581150212326408781090b2a032c3db80df0a7200342a9861b177903062ca84cb099a001c27a86cd057e17d422a82030a721edc06f8205022a042407e832f06760cf4501895113ca17ac160832d086208c47e4804501820be450086970ba6273427c87f50ffa0db429d86b505063af41d2814e89eb133400390ad067a25444fa83f509961b3415f80070a721edc06f8205021215bc27a8143038602247e886850642326a266c4cd067a268a27ac33d140913be2a8800681cf027479e857701cd12f630584b6889f0234096406781d2039c03385a6852f0a5c14c8124837317ec0dc4113938e276408989da835b113c0d642c78c3a2bea10cc7a504321612137c6df0c4908663328218838f10ac84041b99f52033c8389007038e1a3a096c007022202f4270808301120fb41f381b7037212f422685150f560f8c0178fa7164e3ee409686e720d608ec30d82c70842117413744bd8372001c0888faf097a044c4ac44bd836e001c08885a7097a044c4d444bd800e04441f683e7036e145408987ab0be60f8c33290971dee1f241058d94822f082c08b44258f56001a206d0cb000d0f8e28a8605218610ec2dd84b8817b02f400341118222103425e83211b21044600381b709e612f400381b7057e04442778424822306dc7d484f5097a165400383e307ea44042f9815102220daa270c1d303a2186a088c4310be6006416281ed08ae04441a68d6c83db07b43a0436b81960daa1f1c4f5097a001c1f184e7212e18042ec84e089cf17cc00344e18f221acc6ca440d89ea12f400381b703721a1427084e709d2103425c82bf084a3ee47e983e3215a161c88087911b2913d60038605000e17cc27a853d800e14f42a9452b9b2236242538d828a0f16ec3459093097113d600385f302a2) (ReplayFast.packedGroup 6 0x33fc684839904ca133e4d0820b129d13360f38c791a0a37a426681d71aa513366df8dc304e60e644a744c381121a1404484c18642391a25cc09309be13a4723812d0e563852118c2b505660bf42b087610ede10241188092896f00fc03284da849719343d0824a896b345c68a84a71a3912b664d872b191912a63ef89ca878b14a43e98c8887830cbc1e0806c83f307e43fa87fb0f0e1e141e24471856a11c2252c2b501aa08b42cf410d821a1f4c64f44958c7e1f32248c5610811123e2d986eb06a1121606a822d0b4911c6159851a88df16743de446389a60f3426e85a0887b102488585c881bf19ac06f4419896e424c06f4285850a38b471384ad1c690a161428e3d094e394a142c4a50982391a13bc1430ac206cc20c421784ee0a146df4007842e001a11ac235000d10de8078006842b085400342198432001a029c053000d10ce2798006883f1344003441989aa001a204c7a5000d0f8e1f18006880b430c003406780ce001a200c7db000d0fce267800680330064003437d86fa001a1f7c7c5000d0f86352800687ab10cc00342c5858a001a126c24d000d0f4684b8006879b426c00343098612001a1d7c7d1000d0e96237800687471b54003439b8abe001a1c9c509000d05460a8800687233e4c003436f8fd6001a1b1c651000d0d663e08006867f1edc003432d8d7a001a195cfaf000d0c962d380068647179c003431f8a46001a18ec857000d0c6e1f9800686271f94003430f9fc2001a183c80f000d0c0618e800683cf079c00342fd9f2a001a17ccfa7000d0bbe37e800685d73d4400342d18a2a001a15ac5f1000d0ace2ea8006856317d400342ab8c02001a154c5fd000d0a962ed80068547175c003429d9bee131c60a42998552001a14bc5170af10a566978006834b364c0d28c448523083c101428780ca4022140c007086e43220ecc4f103b109ee01b903284f33b2c2424275a0de001a136c4290721003e22b800e84d31d2480a426380c620ba12ec48106260532127cff7036108de03c84c5023908c60d980d2830b427c07441438bee42e2086c143030a04320e9c1d303a20082116c68500263aea115c22d15f9085e7f387ab0699016602c80130d09081622c843483e307c46d68c4f042e0a041f08c8683e30a1c136827918e631341f08c7a83bb01e41068568838b129c0ee41bf8506391a0a1c2691b6d043e362849e814f029c1e840fb88520fac7d68227066a071402a40f98cba035634280130cf9032671b8e5d094e3922040c20304160a2202dc0d50f2101561a290a2805b0c6c6d640138462020431d86370cf6001c009829505363e8407c86d704ba37d2009c2610cf608c402a80810c6e18e431e8dbd0c76183430585f301f607c401682ad096e03243c98e8500262d9c57b874101d2043c02d86d910da37e2016c5f30c6e18e4807863d046202046de80550c7619ec305862904c200b40a1841f1de23bcc2d183070bfa24a42ed81bf01860d8419a82230e821e4c5b38e850025050e04082310c7619ec0a141f19ba61c9c6f240c984c2032471886d71be9032601b8057073618cc70182d11cb5004e181826110da004c70987271c89004e25b83931de21b840098009067e149c0648758821f103c85040fb80aa14544548b66810319ec304853c80ab0154040904905560abc316408181f60204157863b0c6e043c36b8c2c821f18dc31d808101f607c40878d8683e31b5c04040fb8cf6020431b82af0dae081202ac63d04620abc31d802d1b7a020414c82ab0c6e19ec1308c390286377c72a85e50f263a1402a8e5720da03ea0a1ce2d187212a471e40f9849e38c2040c2ab046237f415582af0cf618ec07c90491de618e431b8007083e17c48078df7010234ec66b8d6d1e5e18040f885d713a503e60a18dfa81e7165c85540818a060a6415582af046218f431b867b04c2154c6de80f3059a1bcc02b87931d0a02046fe822b01f22d9c34c84370216031c7a18f3c84573e4c20f40818cf608c415782ab01e6101437985030aa6182c2ed85d5018e3bc412e867b0a06154c31c863b055e182c15586f3018e3bc404082610c7a08c46de82cd00ae1e4c74282990c6e03e45b386990862042c021869c81f303e46188c05206a30fa07cc4a9045601546ed40f38a06154c31b860b01f2142c281855301e608dc2ca80ca84bb304c2548df881e70e4c778889701e503e66ff8c3d049e0e4c07c8ce8849f39042548c3c846f2eec2548c94840b081462242358daa1f445b342318cf61312117cacd0d3628f2116cba308fa2ea2115c4a90986390a040c0811c8a31042548e32842b0a4410a42298aaa25b210ac5f10b120dbc25c40a7814e172a102c4a91c9100b66de802d006e309a040c0811c5612d4617408189860202101c2fd0d36262a0f6c1ed0e7d08060998135128104c64c9813103ff2a0c099896c83bb350c0d08e10835f01e40d7419f8e7a1d6a0bec61d20f62e6a019c033000d052e160843116560c8a019c5f3006501ae0358fe30601050e60a84a91bed04567028df7094e37ea085c40f1f9d04160ae81dc81cf001c19e84cb00da118c50440c180da0bec33384ca814b338c67284a719d9008e19780c1021e03f408480a501ce008c0858115020a04f60968039171d04560cf8bb08217008c060810901fa314c00380c1021e)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3944055803a01140ec800b084a2c9c20286dd05d501162ca84d306b2135c0228055064e10941f6800b1daa139c1e880c280ab116c22e83e707da0064005801d036a01bc25d8ed30c2e0f242108047063a065c095843c808f028c18a8066808b002c768801d03860704091806f09763b4c022819707de0c6c06f4045888e0ef42089080803b1094005801d14162c9c3d78fbe803b011487e83e716ea0074269822d09de011c216834505421ac42ca80cb01d2139c1688abb07a21a4c040404787ce07041dc81c321fa2dd42ca83431a5605ec0908269008e039406582710fa60c7c3e48ca4808b002c593830906863efa00ec4d30cbe3e42005c26b081a011402a83ed07e2002c3f78595003a117422d801908c6134425f80fb040e04ec1a4401d808a0aac02a83ed07e2002c20084bd0a5e0f84404801d0f9203d40c28f410a5203ba00ec045055601541f683f107ce03ac00587ef0a5e10041f08809003a0bfc06881851e82123c0f88023177103ae33180eb1f7a030c0dd400b808a01541f883ed001603dc84380fb8802165426984630196138c2b5401d803a042c7a540f7808a01541f884be81eb1f240cf401d81b2007202ac04509a6137402a865f06f901562ca8055008a0aac0e081c302f22aec0b04055808a015433f863d055607040c182f107c210041348121038620240a78149008212fc07282710f9203be3e98ca481cb14a410182890416039202ac045055607040bc81830302070c20083e100aa1ac42ca80fb1a560d140b0870701e9015602282ab038205e40e1840107c203bc2ca842b01f619c402a40ef81de16ec1e640ef89a6011415581c102f2070c20082b501de032c02085190d46078a077c3e1008a134c26e82990f6a0c1c02282ab08020f8440482d11576025c44382a1010303bc10182890e46082c11e40458b2a011420680cd012e01140f384a1054e03dc040804504d603340c48045021a0d2207bc2a7077e139426940cd87e204b2022c4d307c211bc1f680cd07ce008c0be82671ada01147078c170d663de41e780f706c61a5466c404587c211bc1f680cd07ce008c0be8267008a306c3598f7906c6135c190404587c211bc1f680cd07ce008c0be82671ada165408183530d66067c0228c8a84cf11bc1f3802302fa35b423783ed07c220242ca83530452082c3c8417d88de0fb41f880cd07060f9c1f088090b2a0f341a985bb042a05f43c887c90452082c2d4417d87c211bc1f683530d66134c2ca80cd1b2a05f4624810301ee328c0228cf282fb202423783f10b2a0fb4066838307ce0f342dd821507c20d4c35982671b2a134c19084d70af606d4261817d0aba044a0bec20b12b103361948491037611bc1f081d907ce0a9c1f883ed06a642bc2c488090b2a033422e845b0032107c87584211fba135417182df02fa192c3d644d58196422c1338370819b12442378595065206ec1f083ed06a642bc40480cd033d0ca623783f107da0d4c1f088090f221f24194820b0b2a08a2194c491037611bc1f383f103b216241f683290b52116c8458019083e43ac203449188de07641f683e1036a167424886b30b9111be55d83530382070c1f085950d66048c0b0804908de0762268c4d306fa419c20f4327864e113c0de44cf864206fc00f44cd899a02d4058898a899b02d451c44c782120382076c30501da049213ac2f704ea1cca261c7251a3d0dfe1bf815c84f318d413c822488ff11fc67844c181fa14aa207c1c3007e2e3a1bbc49102861bfc0ec40cd83c2033213ac40f04e90cfe2a184d2857304cc4a0407186320cfa032c09500ca20b403882b883ff0a4c1dd8376826307fc1b08135026112c627d84fd004a12c401041218dea3c241f68120897f427c216c42d05a112f680a874922160c8a1e5c35500e20f2c58641ed89ce07b21d1c0f9045a0e8a079c2a30a2e03ca140c0391e820a047ae44b98cba1a2422480248937069c0d08d1710b6351224cc3d31519049e2b08126892f0bdc0344485856a0acc77c447997d636442638d8281ab198406a444987460ebc83544339c0a305425f8dfa88331b8c78e427784ee385214ec29d1c090bf66a28d43094e3522118c23112a103b607682fd0a1d03b612f8497077e126430580ed02490abe15a82b30efd048674681208463082c4d1410d89a6079c250843306fa02340d98edf056a05442278d2b0656032c04684e504620e6c22482ab21ea1acc81384ad091e0432155c4e909a509de70d84a71c2109ae25c84d283cf0ad4155826b03ce0234043849b093212f413b40c98416080a040c08d0a560ad41cd8809068a1ac404080c8854f0ad4155426b84d6079c04682a721260aba155c2a305550abe15781b7083d0abe15a82af011a0e6c20c42af811a0ad42b08409036611e2153c26b03ce0234260426b83ce004c046867d0cc2389c0f3808d002619f4330822d0cba12140d9829b055e0a9c15682611bf6377470a8db91a2e392c72785331d0e09aa25cc3cd07330a8c2a941e78732079c2694399856a0184032857b0b760aaa0f3c12d0972022401c803b1dc2079c6bc8c8d01e23a9c67041e7825a12e401d81bd1dc200e40f380891e1600f426185890b3a3f5c26684cf064213446f48265129e0e6473144d19b22075c64d44cf89a209fc67e8d211a0e0e6426744d19a4a) (q (ReplayFast.packedGroup 6 0x15b42438503030e24140b480e1013204ba001c0bd1f5500060248039057e076408a83c70e5634747238e3509460a0c24180051b7e0d9400187930f2e1e64742875f0ee2005c13082931bce205c1248d49072a01840c98595010e14ac0008c9b003a05d400f401d8042065c04e9006802f3a1401c81d9022a0d34181801705ea0c6400e40179c8e005c4368de6800b38d401a81d9051e0a7c01e8de7069a0d3c11f809304260c0c17480a500c2038404c8d49023e0e5c125400386ca14cc1128261059a0d3a000c03503ae000409c81c9000600141238709017101260ec811503323eac02482768073076408a800b00663eac13b8039009314ac0d384b4807304540ec800b1f5609dc01986ff064a14ac0d08d49038a126a017c6df05f100b609a813711f500261ac904b005a002409284ef002a01f2016c01504c200bc2778094802b0d6400a804900120054130868503b200f405e8083171d0056269801504c213bc34240158012005401681250a420762016c0150012098401c8083027a13bc275848b049900561ac8014802f012c13b40158012005c04180bd04c2103c00e8277050a3a9c10b8543005a0054025c04b04fe09cc6d084a71b3d012e6df82651bcd005e130800b024a13bc0ec851f002e06a41a6831906b601ec5df8bd301e22fb200bc1d9001609840608432802b002c038834c80130d641518009079a14da004c2d100120354025801701023e841308253029a0b3c061834f073a003c05f823508ae3c2c17380151f8d020613082530101005e130804b04a603540048017010342ac29b84230185005e130804b04a6035400480171e1616541fa83810f7207a40408478802f098400b404b81aa0a9c02540c384c20d3419e829c80973b8c061400984c23eec00482a70a6d002613084b71f4206a400482610c92012c11c8441004a19ac13084b701e6002c03ec03300fa0d6c62140f384c2108c1a640c39f4206a2004c261096e3e84004851f018500263608fa104c212dc83685350012124c3248467166a03cc080835c81e70edc07982fb084a01b2004cfc70012005429b82b504c212dc24e84b10bba08ac40f82208187058c0618e0481f717b406b81f50ea21e342da90d281f3103407bc5950016246c098815d0d6603dc0758d1e81ef002c48d813102ba33f207ac5950262002c0ae832f0db61b5c1688f4d19fe0b2468040ef86460bfc75b80eb841e08a2072c5411fb1033626980e51556002c0c385951316083c7a680cc81cb2aac00581870b2a262c10780e5142201dc33a866c81cb2aac00581870b2a262c10783450199037e06f86d70db6352a06fcd3f0da234f2066c405054a032c2668c66819310dc1d286ae8187305423e8dfc81530cfc01640a3817a020c5c785950016028c1188d6c8147138401685430152028c0228061005a02f40548e051be21d5413f8dad0d9240c43348e08805b02a400580c3011a35b47028595005a2dd433a8230805b16540548d6d018602f46fe84ef0112023400580df0eaa08c4288802d019e2d9c10f900709ee3cb470383330a5100b606180890b2a002c04180a91ada023405e80df0eaa08c42888dfd09de00b45b3821f200e08ec796828105f60f12016c0c3011a03240058089019a165404180a91ada02f406f875504622bc410f8b2713ea3dec11d802c81bf02a402280c3017a023476f8d28819b165405e80830a0a3b840548d6d0186023400582310eaa3b3422282f0819302f46f840c381520c8470240bd836e0112054c0a9057e0a9c19f82511bf902a6054858b105a16540058dfb1ada0a0c00f80a901f208b457840a989d20cfc6fe40a380160984182811109d612840f3858f1a51020e0d980448103002c15382bf2106133a037c5491e65019e19e854d016639c41fb4045808a019c158868280cf002c26980bd09d2113c033821f0951019e6bc872b1b2101160058fa90b2a02040338231080a0a8c17b85bd069a044402282bf09a606f401d80a30732020c26f84e901d201bc3608ff104ba1ac4240814109b21cdc3f680a88147002c0338111037a00ec2698595080a0acc02280a3057d020620282b30016019c0888045057e165426981bd00760204051c263087601bc3328ae920d61ce4348871707760bb43654081808a019c20284d305660bdc2dc82bf0732137c03784d30016044482f86c703d61a1a037c00b069a132c2f04067880a134c0468398808b079c1e684a10b4100be151830e8017002c2694023819612b200ec0a50a5603c4070400b803a002c2ca80cd05a217e42028abb21c63e142ba82a30856154c06586b1011a02241a490270a22008c34f87d30959008e14485290192055a00ec00b019a025a005c00b003a0114033806f09ce0e6c040859505a210942028f4d012e3d9459382a3109a032c1f882eb001200bc0118b350789020602290d680df01145054067801600740ec8045012e0f9c2268f4b0612104c1724045808a02f202ac2a3080901262069054808b0074022812509de0764024840d07da43d423b857f0669012600c804916ea0c9418e844b063605d4023805501360ea202ac01d008a049427781d90b2a127c0b0860f03860f2482c404987e60074022812509de07642ca805507ce071c840857f03860704065884d082601240bb86d3015203a41a1831903ca) (ReplayFast.packedGroup 6 0x25c403483b30f6625b2068c0170a9217bc4b2833706b20772063c595043e25ea00bc0170b2a02064ba85950bf2263a00bc0d90016005c0638032802f03b40408a3d0162005c0ea80a5019608bc3588c9c818f000c076801701b2002c040820b003a038405d876702da034200bc08101da28f421380d900162b5c499801702d6031a076c5f901b103a603c81b081c324cc51e8079098a02c419d811c81b3087c557408180aa03a40c3820b03aa07bc04080cd155e109416887050d6a01d452f80d90d5a0cdc2f6879b018f02ec7858a9a80eb0b141688425089a10ac69583410fba1e7418680c70a4a0b547bb80748103020434b843900aa17e41c980e1154d03a602a800b010e2abc1d2808108ae1a5c070c119149d0376113838881ab13bc18740d38d422faa068c777035d023627f808c806b139c01a402b89ce00aa064c4e701a501662738058814f139c05340c589ce0b72061c4e7223502a62738740811b139c2e540758dce01d2044c00d011a022405485110699030660a81031909001e27382d7064a0c740e78d69089a002c21485e31f6e117c87181fd06923d84003851c817f0ddc00040bd88f6132205cc4b3037d029627382ee81470664082409d85661e2a04ccf2503b1024e22b814a802f082400b408f841607e2041c08301b9021e005804881030bdc308407f8566160203ec2a30a5901ee22a831680e3002c1f4406f88aa0b2a036c2610515019e099807e80b71034013c361001605743598131004e08a468f4027804e0d8409886b30016057437582d2804f0d8409886b300160574568899307b2174c1078067142e009c0f98d1307ca2a72013c36102622b444c98067142e083c005815d00da077c79080d1004e0c7402d406d86c203d2033c20f00ee019a034c98f12b216c44b8405f8d62315c1488c5880af0f0c000405387ca07fa027c38507f5012e26e80d48093087c55540458b82326a020c4e304bd00f6214838c807300b415c4037828a063a01ac2b30ac2023a010c55301d9007e0458085004100762b0819900f20c8415784a51885005e2f6816d0266174417983fd002e144c38e8172802b049c2bd4013801600ca007c041075a0312002c03f0cb5000e001835300061c9c390872b078e00140058015003a003c10f801f0f6a004c31e8039141237041c7827d0106311a00fc00500161cac001801d043e115c71784a91b21007610f872b0e4e00143908003002a0f1c00e87b50f9a183457b80e901b2122200ec01d019e00da00ec7391c5e00da00ac2b50e76398c7348639002a112437c4015897209d2002c03300063c2c393872b07b60f4c1ec80150bf2001418184d3084a0b442fc801d07462d9c3e68e60803b2d9c3e68e6109d2311c0d58d94800b29ac00289fe802b0f4c0018f0b056a18bc5488435040a10fc22b89bd1492083419b801502a22a2c06d8a8c802b083403c806f093100163d98a4c8007000c002800b006617e41ed83d307b229ac2f189fe800b000c27387270e421cac1e38595000a0ebc88384570d76014c59386651cc22eb410d83a302a20cfc064848d1e5a03347c88e671c76142c64f80cb05c21b5c705400589ce001400a873b04ea398c31b84b8802b0bdc1b78615002a03a438d8488802b0bdc32f80690d7e0a52002c0150586001200ac4e71cc62ea47308615164e07ac36f826f05661c5c72f82a90cd6005427782970001005635586c31cb9001600280e901b211fa002c615164e197c01286df006d000e27387270e560c4c3638003003a007c00a8005006a00f43a68e60807b11cc01bc0e901b233ba01ac59509ce0c4c180834b0db23814054822d02a203a40658346800b007c0018004802b007c001800509ce1b1c189870d08d2007c00184530e4e1cac1e38035059a0e9401c8e610c8a191c3598e351b7e15b415982a9002a282413d86210f02000200ac037002a0f5c13c85528073004c50483d714e100d601c80130c7200d201cce610c8a191c01c82b7050e02340004039869e01b4702401f803a000c27386c706261c3422983950e4e1cac1e3843506aa007c0cc840d007211a40d682551daa00f4730817f03b20004044808d069e01b4051403d802618e41e0834f1c1500e601c803d069a132c7058fd31c0900f61668361078e09841ee87d50f2a089c1d587b502fe091201cc34b0db238143da8e0a806b0d3c0368e0a803f00740018453086a139c390803307a2272c55b8ab30ab6177c3a8401d80061c9c39583c716ea0074102803307b628245ba820500660f541aa81cf09ce1b1c18987110e1a114c4bd820f006a007c1e5807900020c4c38884e71cc22fac01f8442803f25ec1ac8aaf0b36007a01ac97b045a004c16c8359155e007e51780b7155500760018b75000b087c002401786161d2a002c03307b229c2001c00b006617e41ec85cd01f100062958003000a00cc0008b7501fa042400b80a5013a0382002c00303b200040198045000a119400d801783b203f473e80a4800b0004001800d0065000e00181d90002066425a819b05fa018459884c68007076400080831fb2017c26080a4800304540ec82bf000609dc0008083012a098414f81d9000609dc37f872b03b2020c7ec805f014a018c0278dbf1c8e38d46a48de7042218d401b88170f421e8c3f1879500ae088c16683610672))) (q (q (ReplayFast.packedGroup 6 0x33402582c5016a0112004c005064a10040cc8627085200040ad8127002a0cfc7948759068e012c004801b07be08541c2838108b6013c0d484ab0e860dc416083a68037000400180fe8013002c1f58345048612b2000c00b000a0664018800100360c8c00f840d0012007401184010b2a11ac313802480470074004840d0002007c04581991ec605740af82a501920e4200ec001081a007c0428005003606640158429007a0fac1c78417003900260058031081a044c000801f010a022c0e9800500360c8c15f859500460024214803d07d6107420b81ec8047001400f8595081a0004042801b0332008c0ae808308520d5c1c5844d003b00742304023881a007c002819907d616540ae401f800a006c00080310332051400f8035006e00b4011803b0b2a0562011c001003e006c011402d805a008c20a806302a500b61598425061e0be427286e500fd008e18884d2803f0014212800b0062044c002801b0646007c1958023057e00b4004c7910016001400d8323006201cc0018009129100b600f80230332006c002842908360be430a8b2705a2185c3738fed051a09b435482390cde2ba2015c00b000a0cac018811300360c8c0cc802a8047002c002801f065600c4089801b06460664011802b8f2200e468f40238062001400d801f0332051420d825b07c5007e0cc81450045006e0cc802f0036051401a801f004700ec2ca815a803f002c0188199005e000400d8035005a0014195821f0f9a1254306844d05a210043d48bf500ea00ca00dc00b00560004017802d0dbe00c40028199007e008c37b8049003e006c0a383570aca222406e80258d6200ca00fc5610566021404581d3003e0144046802480a312bc38a818d028501260aa832a804700fc002802b07d600bc016800100621f3424a87b50c8e002c20085950a62090c011403f8bf20012015c001005e00b4002819900560acc01a8561007e022c204800103320e442ca8703019100be206802e807f1394187403384860a2464e402f800a00b40178447005610a4019841507be0b447c2846080670014016802b085200bc22380310332063c371806110b60ed400d81d1080604fc00e85c48057442c015402d884a0012015c6b320b610bc24b4001800a00ac0cc8095000200c4785841900a500ae0cc8005012a00041a18309084a002c0188199000a00042ca8095068a0dec1a182ad0bf20b44190802b005a1ac41448243194100b64158fe700f900ae0cc82af000a00041688095068600fc5b3849c8003002c0cc8031000a00b41578419000217e421282bf07460be459380571382158c12c816f0056037a000c199006200b41578419012a00141f280651f9a066404a80630536024401f8000805b165400285f9001600c40cc8095000a00b4019820f0bc62502019c003001600c4016819901ca252400580310226066404a8073000a04cc30c80e9084e1dd407b89af0ed60fac0ed80ab0dd900b6005819901ca00c40898361005a1bac3598d1e802300141f786b300221ac4391835118d603ac6524031800a0fbc0088191080a0acc01380310bc603da018c005084a112c192831d03323fac04d8097076a01c2002c40d0009008600589ca800b002c0108005139500a635b8d94800b0cb4010800512f500860058005004216544a14021839e00842c8800b000a250c01483d9040a259a014c00b000a250c17b8199040a033c838821d02ba19940408029057e035419083a3017100a62008f0b06420e8c688402185ee06e2002c21f0009007614f8170800b002c4e58fa9000a2abc01480a50016272c00e8021155e00a40c58a910ac2083c0ea8199155600cc2e98a71057a0272014c0290016152455981330ba200144e581cf0042083c0ea8199066e039c5298049039a2aac01881db15221e0c02887f714e2273421882270c0d0126277809302ba346a014c005003a2acc200800b0a92272c10781d5039a076c3c1876914b5007600582bf139611640e78021041e033c8388665058a1ae45388241081a2aca004c20f0266093c3a540058016272c1078199064201e422c8059019e41c4004806b000200145f640098016083c01089cb00f241c438280cf0cca000c19084c5003a3c2c3858ab3152204cc30c80e907fa0ffc3b987750ef2019c3e7876b0fe6059c1cf83f703b6132401480cd015602b4057847b0c3e002403e805d060620aa019c1cf0ac211c424281cf08b210c415980a7019e41c405080c306f20862010c00b0042083c4e58a2f019e41c422c80b1067600cc05284c5064201e411b801d00b201ac3b380bf0fe202f2019ca2f041e00ca010c20f145e0084019c0cd016e2aba010c2a30042150c187402180160e84107800313962acc2898a2f0ba205945be868c802f1c94621400b80b6005c06682a30015005e02d80170bf2012200bc2f70017000c005820b004206640f7830f09de0c8403c80170afa0e8c5f64017804201e4005820b002e035c6588cb905762f12010c03300b6021c1ac802080b7002c10580170166023c36186d706cd0086019800b002e0e8c02a8087004201cc08b400b8b2a031c16880170a92031c00580d70bde1ad40348187041a17e402d80cd12da036c1b6896510061ecc3b6811b12b101a635a80170a92031c00585ef0bf210944808705041a034407d80bb1e16) (ReplayFast.packedGroup 5 0x67410f800700aa102c012800b000e003c0008009000606740cc800506560154205821f0682038c069820f1291003e0028f4d00160014004832b000606640038001033a0154205821f001e0daa003c191000a087c004832b081a009c00384290856032c0084007800a112c18e81cf043e0004004819d0006005402384210252005c846800706bd005e00a80050896031418e81cf000200240ca80030656066400b834500860fe41b98f52802f000400481950006005420285bb033a001422580c50332134c0e7831d008e10840e58215043e0cac2068027019600441f581fb069201bc026804103521f4c29481a500bd00567aa8004800710340028003012e006c0018005002a0fbc00b86b3064a0024195800107ca0ec41da801d01de19643e48d1e803b1acc00280090656421c09885c68037000c002809f0029000e00b8005002a111c062910d064a0c741f781cf0332006c001842b06820d1400e81cb008e108200ec01d0d660014004832b0002007c0fb80eb00d900761e383db003d000e00d801507de005c00e80030d660014004832b000207dc114820f19f635441b480f6803f1acc00280090656000432c80a30f922f740d58d02803b001422380c5221a0c9418e81cf03320f9422e81cb1f960d2200dc005002a111c0628325221a0c740e7819900360f9422e81cb0842101c18a8348803700240008194802f001400a910d064a0c741f781cf0012066421483df08060d5473b845100f608cc1638106802b002c0018113000a00241958001002a005c00d83e5003a250449e86750dd601dc5ee852f17b5007600b8009041e33f200dc00b0226005c004801b041e33ea00dc00b0012001419585f91291005e005800500120cac10040158b9a0012007c6b100020a4432b4009801206642ca840d02b900262ca840d0012003c1c28375000a0f7c1f58015085200040cc8541084a0b44593866506b2043c7698098801f00541ac8199000a10a47b48009001e10342a08f71002e0cc412b8308802f002420681990c4e00142148f690a823dc400b400f881a006c1c3800508523da400481990a823dc400e800f003e005e2fc8016803f0d6400a401d800a1ecc000857305b60d14236401b800a10a47b48009002a0664191846b081a15040078f7106b2005e005800104860a243588c5b1782068c64740098012005603c8001000a000c60e83eb070a1a1400b8c468013103400284290332150400480151ed2173476d401583321504002842907be3b6c0e7831d08963d54023837e801310040cc862700020014192800903c20cfc3ac834700360e1422d804f080a16ec2df857b06fe)) (q (ReplayFast.packedGroup 2 0x64000800500aa165400384590aa602240548af70e8a026c06580c0801b41c4002400b8012015400080050006087c269831b20e207ac30a855315ee022404d800500060c6c34e8028801300045ba8004800f00040068004800301540008186800b087c0108003802600060058003000a002419580010332) (ReplayFast.packedGroup 1 0x3000a11d4000400380120014003800d0c2a000c57b809b1ad9000e26980090016003430a8b270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24257 : (runProg 6 (evenMask 217) (s24257,get4 s24257 0) p24257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h56 h60 h64 h72 h80 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s24257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z5364 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1470 29),Z6806,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7663,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z175,(R Z4247 u62 62),Z175,Z175⟩,⟨Z1005,(R Z5633 u48 48),Z1005,Z1005⟩,⟨Z1730,Z6971,Z1730,Z1730⟩,(R Z2677 u120 120)⟩,⟨⟨(R u8 Z363 8),(R Z4919 u62 62),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1147,Z6010,Z1147,Z1147⟩,⟨(R Z1920 u103 103),(R Z7197 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2997⟩,⟨⟨Z547,(R Z5152 u48 48),Z547,Z547⟩,⟨Z1347,(R (R Z6466 u44 44) u108 108),Z1347,Z1347⟩,⟨(R Z2183 u108 108),(R Z7441 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z5426 u48 48),Z906,Z906⟩,⟨(R (R u93 Z1499 93) u125 125),Z6834,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2517 113),Z7718,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1028,(R (R Z5700 u48 48) u62 62),Z1028,Z1028⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,Z2770⟩,⟨⟨Z429,(R Z5000 u62 62),Z429,Z429⟩,⟨Z1190,Z6106,Z1190,Z1190⟩,⟨Z1963,(R (R Z7276 u44 44) u108 108),Z1963,Z1963⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z571,Z5196,Z571,Z571⟩,⟨Z1383,Z6586,Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z7492,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z5494 u48 48),Z941,Z941⟩,⟨(R u29 Z1564 29),Z6860,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z7771,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,(R Z4450 u48 48),Z292,Z292⟩,⟨(R u93 Z1070 93),(R (R Z5766 u62 62) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z7080 u80 80),Z1821,Z1821⟩,(R u56 Z2841 56)⟩,⟨⟨Z488,Z5060,Z488,Z488⟩,⟨Z1229,(R (R Z6266 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2002,Z7341,Z2002,Z2002⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5256 u62 62),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1410,Z6726,Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4172 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z5567 u48 48),Z989,Z989⟩,⟨(R Z1654 u128 128),(R Z6934 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2604 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4564,Z343,Z343⟩,⟨Z1124,(R (R Z5845 u48 48) u62 62),Z1124,Z1124⟩,⟨Z1854,(R (R Z7121 u44 44) u108 108),Z1854,Z1854⟩,(R u113 Z2927 113)⟩,⟨⟨Z510,(R Z5100 u62 62),Z510,Z510⟩,⟨Z1307,Z6378,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3382⟩,⟨⟨Z696,(R (R Z5305 u48 48) u62 62),Z696,Z696⟩,⟨Z1441,(R Z6779 u80 80),Z1441,Z1441⟩,⟨(R u109 Z2362 109),Z7606,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R (R Z5371 u32 32) u62 62),Z778,Z778⟩,⟨(R u29 Z1477 29),Z6812,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R (R Z7669 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z4258,Z182,Z182⟩,⟨Z1009,(R Z5653 u32 32),Z1009,Z1009⟩,⟨Z1749,Z6977,Z1749,Z1749⟩,(R u113 Z2708 113)⟩,⟨⟨(R u8 Z367 8),Z4939,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1158,(R Z6042 u80 80),Z1158,Z1158⟩,⟨Z1940,Z7221,Z1940,Z1940⟩,(R u60 Z3009 60)⟩,⟨⟨Z555,(R Z5160 u48 48),Z555,Z555⟩,⟨Z1354,Z6486,Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R (R (R Z7454 u44 44) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R Z5441 u62 62),Z921,Z921⟩,⟨(R u93 Z1527 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z7735,Z2522,Z2522⟩⟩,⟨⟨Z244,(R Z4338 u103 103),Z244,Z244⟩,⟨Z1032,(R (R Z5720 u32 32) u48 48),Z1032,Z1032⟩,⟨Z1787,Z7066,Z1787,Z1787⟩,Z2780⟩,⟨⟨(R u65 Z446 65),(R (R Z5010 u32 32) u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1196,Z6122,Z1196,Z1196⟩,⟨Z1971,(R Z7294 u80 80),Z1971,Z1971⟩,(R u60 Z3067 60)⟩,⟨⟨Z579,(R Z5206 u62 62),Z579,Z579⟩,⟨Z1388,(R (R Z6630 u44 44) u108 108),Z1388,Z1388⟩,⟨Z2241,Z7498,Z2241,Z2241⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4116 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z5521 u32 32),Z960,Z960⟩,⟨(R u93 Z1581 93),Z6871,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4492,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1083 93),(R (R Z5781 u48 48) u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R (R Z7088 u44 44) u108 108),Z1828,Z1828⟩,(R u56 Z2846 56)⟩,⟨⟨Z496,(R Z5071 u62 62),Z496,Z496⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6306 u80 80),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2040 8) 56),(R (R Z7377 u44 44) u108 108),(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5263 u32 32) u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,Z6735,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z7567,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4192,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R Z5593 u48 48),Z993,Z993⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6940 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4632 u48 48) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1133,Z5954,Z1133,Z1133⟩,⟨Z1863,Z7147,Z1863,Z1863⟩,Z2946⟩,⟨⟨Z516,Z5118,Z516,Z516⟩,⟨Z1327,Z6406,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z7425 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3395⟩,⟨⟨(R Z720 u80 80),(R Z5319 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,(R Z6785 u80 80),Z1447,Z1447⟩,⟨Z2382,(R (R Z7616 u44 44) u108 108),Z2382,Z2382⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5388 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z6819,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4276,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1020,(R (R Z5661 u32 32) u62 62),Z1020,Z1020⟩,⟨Z1754,(R (R Z6994 u44 44) u108 108),Z1754,Z1754⟩,(R u113 Z2720 113)⟩,⟨⟨(R u8 Z371 8),(R Z4964 u62 62),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1172,Z6058,Z1172,Z1172⟩,⟨Z1947,Z7242,Z1947,Z1947⟩,(R u127 Z3043 127)⟩,⟨⟨Z561,(R Z5173 u48 48),Z561,Z561⟩,⟨Z1358,Z6538,Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5468 u48 48),Z926,Z926⟩,⟨(R u93 Z1531 93),Z6848,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z7743,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4362 u62 62),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1036,(R (R Z5733 u32 32) u48 48),Z1036,Z1036⟩,⟨Z1811,(R Z7071 u80 80),Z1811,Z1811⟩,(R Z2784 u120 120)⟩,⟨⟨Z471,(R (R Z5031 u48 48) u103 103),Z471,Z471⟩,⟨(R u8 Z1204 8),Z6138,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1987,(R (R (R Z7300 u44 44) u80 80) u108 108),Z1987,Z1987⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z591 u44 44),(R Z5224 u32 32),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1394,Z6713,Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z7509,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,(R (R Z5537 u32 32) u48 48),Z970,Z970⟩,⟨(R u93 Z1591 93),Z6893,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z7784,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R (R Z4523 u32 32) u103 103),Z300,Z300⟩,⟨Z1108,(R Z5800 u62 62),Z1108,Z1108⟩,⟨Z1837,Z7101,Z1837,Z1837⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z500,(R Z5077 u32 32),Z500,Z500⟩,⟨Z1254,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1254,Z1254⟩,⟨Z2067,(R Z7400 u80 80),Z2067,Z2067⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5280 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1422 60),(R (R Z6741 u44 44) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2336 45),Z7575,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4212 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R (R Z5606 u32 32) u62 62),Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6944 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u8 Z355 8),(R Z4666 u62 62),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1138,Z5978,Z1138,Z1138⟩,⟨(R Z1868 u108 108),(R (R Z7156 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2989⟩,⟨⟨Z524,(R Z5136 u62 62),Z524,Z524⟩,⟨Z1333,(R (R Z6422 u44 44) u108 108),Z1333,Z1333⟩,⟨(R Z2157 u44 44),(R Z7429 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3417⟩,⟨⟨Z729,(R Z5332 u103 103),Z729,Z729⟩,⟨Z1456,(R Z6790 u80 80),Z1456,Z1456⟩,⟨(R u109 Z2409 109),(R (R Z7636 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5403 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z6824,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z7707,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4296 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R (R Z5682 u48 48) u103 103),Z1024,Z1024⟩,⟨Z1760,(R (R Z7009 u44 44) u108 108),Z1760,Z1760⟩,(R u56 Z2737 56)⟩,⟨⟨(R u8 Z377 8),(R Z4986 u48 48),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1180,(R (R Z6074 u44 44) u108 108),Z1180,Z1180⟩,⟨Z1954,Z7259,Z1954,Z1954⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z565,(R (R Z5185 u48 48) u62 62),Z565,Z565⟩,⟨Z1369,Z6554,Z1369,Z1369⟩,⟨Z2231,(R Z7476 u80 80),Z2231,Z2231⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5479 u62 62),Z932,Z932⟩,⟨(R u93 Z1535 93),(R (R Z6856 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z272,(R Z4414 u62 62),Z272,Z272⟩,⟨Z1040,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1040,Z1040⟩,⟨Z1815,(R Z7076 u80 80),Z1815,Z1815⟩,(R u56 Z2797 56)⟩,⟨⟨Z480,(R Z5045 u62 62),Z480,Z480⟩,⟨(R u8 Z1213 8),Z6154,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1998,(R (R Z7313 u44 44) u108 108),Z1998,Z1998⟩,(R u127 Z3255 127)⟩,⟨⟨Z605,(R Z5242 u48 48),Z605,Z605⟩,⟨Z1406,Z6719,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4152,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,(R Z5557 u62 62),Z984,Z984⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6912,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2591 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4536 u32 32) u48 48),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1118,(R (R Z5823 u48 48) u103 103),Z1118,Z1118⟩,⟨Z1847,Z7112,Z1847,Z1847⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z506,(R Z5086 u62 62),Z506,Z506⟩,⟨(R u93 Z1287 93),Z6354,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7411 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3351⟩,⟨⟨Z692,(R Z5293 u48 48),Z692,Z692⟩,⟨(R u60 Z1429 60),(R (R Z6757 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),Z7585,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4232,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1001,(R Z5615 u62 62),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6952 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2664⟩,⟨⟨(R u8 Z359 8),(R (R Z4702 u48 48) u62 62),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1143,Z5994,Z1143,Z1143⟩,⟨(R u45 Z1873 45),(R Z7190 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2993 u124 124)⟩,⟨⟨Z542,(R (R Z5143 u32 32) u48 48),Z542,Z542⟩,⟨Z1341,Z6450,Z1341,Z1341⟩,⟨Z2170,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2170,Z2170⟩,Z3436⟩,⟨⟨Z748,(R Z5347 u48 48),Z748,Z748⟩,⟨(R Z1463 u124 124),(R (R Z6799 u44 44) u108 108),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2421 109),Z7652,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z773 u80 80),(R (R Z5365 u32 32) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1473 29),Z6807,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7664,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z176,(R Z4248 u62 62),Z176,Z176⟩,⟨Z1006,(R Z5636 u62 62),Z1006,Z1006⟩,⟨Z1735,Z6974,Z1735,Z1735⟩,(R Z2678 u124 124)⟩,⟨⟨(R u8 Z364 8),(R Z4926 u32 32),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1148,Z6018,Z1148,Z1148⟩,⟨Z1924,(R Z7199 u80 80),Z1924,Z1924⟩,(R Z2998 u124 124)⟩,⟨⟨Z548,(R Z5155 u62 62),Z548,Z548⟩,⟨Z1348,Z6470,Z1348,Z1348⟩,⟨(R Z2184 u108 108),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5429 u62 62),Z907,Z907⟩,⟨(R u29 Z1505 29),Z6836,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),Z7720,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4327 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R (R Z5712 u32 32) u48 48),Z1029,Z1029⟩,⟨Z1770,Z7024,Z1770,Z1770⟩,Z2777⟩,⟨⟨(R u65 Z434 65),(R Z5002 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,(R Z6110 u80 80),Z1192,Z1192⟩,⟨Z1966,Z7280,Z1966,Z1966⟩,(R u60 Z3061 60)⟩,⟨⟨Z573,(R Z5197 u32 32),Z573,Z573⟩,⟨Z1384,(R (R Z6602 u44 44) u108 108),Z1384,Z1384⟩,⟨(R Z2238 u108 108),(R (R Z7494 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4104 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R Z5497 u62 62),Z954,Z954⟩,⟨(R u29 Z1565 29),(R (R Z6863 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z7772,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,(R Z4452 u48 48),Z293,Z293⟩,⟨(R u93 Z1076 93),(R Z5769 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z7082,Z1822,Z1822⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z489,(R Z5062 u32 32),Z489,Z489⟩,⟨Z1232,(R Z6294 u80 80),Z1232,Z1232⟩,⟨Z2030,(R (R Z7355 u44 44) u108 108),Z2030,Z2030⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5258 u32 32),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1411,Z6728,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z5575 u62 62),Z990,Z990⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6935 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4615 u62 62),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1125,(R (R Z5855 u48 48) u62 62),Z1125,Z1125⟩,⟨Z1856,(R (R Z7130 u44 44) u108 108),Z1856,Z1856⟩,(R u113 Z2928 113)⟩,⟨⟨Z511,(R Z5110 u48 48),Z511,Z511⟩,⟨Z1315,Z6382,Z1315,Z1315⟩,⟨(R u109 Z2115 109),(R Z7417 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3392⟩,⟨⟨Z715,Z5313,Z715,Z715⟩,⟨Z1442,(R Z6780 u80 80),Z1442,Z1442⟩,⟨(R u109 Z2363 109),Z7608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z779 8),(R Z5377 u48 48),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1481 29),Z6813,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2506 113),(R (R Z7670 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z183,Z4264,Z183,Z183⟩,⟨Z1014,(R Z5654 u32 32),Z1014,Z1014⟩,⟨Z1750,Z6979,Z1750,Z1750⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z368 8),(R Z4947 u48 48),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1167,Z6046,Z1167,Z1167⟩,⟨Z1943,Z7230,Z1943,Z1943⟩,(R u127 Z3037 127)⟩,⟨⟨Z557,(R Z5163 u62 62),Z557,Z557⟩,⟨Z1355,(R (R Z6506 u44 44) u108 108),Z1355,Z1355⟩,⟨Z2189,(R Z7455 u80 80),Z2189,Z2189⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5449 u48 48),Z922,Z922⟩,⟨(R u93 Z1528 93),Z6842,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z7738,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,(R Z4340 u103 103),Z247,Z247⟩,⟨Z1033,(R (R Z5723 u32 32) u62 62),Z1033,Z1033⟩,⟨Z1788,(R Z7068 u80 80),Z1788,Z1788⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z5016 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1198,Z6126,Z1198,Z1198⟩,⟨Z1974,(R Z7295 u80 80),Z1974,Z1974⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z582,Z5213,Z582,Z582⟩,⟨Z1389,(R (R Z6634 u44 44) u108 108),Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z7501,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,(R Z5527 u48 48),Z962,Z962⟩,⟨(R u93 Z1582 93),(R Z6886 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,(R (R Z7778 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u72 72),(R Z4496 u48 48),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1091,(R (R Z5791 u48 48) u103 103),Z1091,Z1091⟩,⟨Z1830,Z7089,Z1830,Z1830⟩,(R u56 Z2847 56)⟩,⟨⟨Z497,Z5073,Z497,Z497⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6310 u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u8 Z2043 8),Z7383,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5266 u32 32) u62 62),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1416,Z6736,Z1416,Z1416⟩,⟨(R (R u109 Z2328 109) u125 125),Z7570,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,(R Z5596 u62 62),Z994,Z994⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6941 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4642 u62 62) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1134,Z5958,Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z7148,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u60 Z2962 60)⟩,⟨⟨Z518,(R Z5122 u48 48),Z518,Z518⟩,⟨Z1328,Z6410,Z1328,Z1328⟩,⟨Z2133,(R Z7426 u80 80),Z2133,Z2133⟩,Z3397⟩,⟨⟨(R Z721 u80 80),(R Z5322 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1450,Z1450⟩,⟨(R u45 Z2393 45),Z7618,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5392 u48 48) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z6821,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z7697,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4284 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1021,(R Z5667 u48 48),Z1021,Z1021⟩,⟨Z1755,Z6996,Z1755,Z1755⟩,(R u113 Z2726 113)⟩,⟨⟨(R u8 Z372 8),(R Z4974 u48 48),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1173,Z6062,Z1173,Z1173⟩,⟨Z1948,Z7245,Z1948,Z1948⟩,(R u127 Z3044 127)⟩,⟨⟨Z562,(R Z5176 u62 62),Z562,Z562⟩,⟨Z1359,(R (R Z6542 u44 44) u108 108),Z1359,Z1359⟩,⟨(R Z2212 u44 44),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,(R Z5471 u62 62),Z927,Z927⟩,⟨(R u93 Z1532 93),(R (R Z6849 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z7745,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4401 u48 48),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1037,(R (R Z5736 u32 32) u62 62),Z1037,Z1037⟩,⟨(R Z1812 u103 103),(R Z7073 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2786 u120 120)⟩,⟨⟨Z472,(R (R Z5034 u62 62) u103 103),Z472,Z472⟩,⟨(R u56 Z1205 56),(R (R Z6142 u44 44) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1989,(R Z7301 u80 80),Z1989,Z1989⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z593,(R Z5230 u48 48),Z593,Z593⟩,⟨Z1395,(R Z6716 u80 80),Z1395,Z1395⟩,⟨(R u45 Z2304 45),Z7516,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z971,(R (R Z5540 u32 32) u62 62),Z971,Z971⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6894 u44 44) u108 108),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2587 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4533 u32 32) u48 48),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1111,(R Z5805 u62 62),Z1111,Z1111⟩,⟨(R Z1843 u44 44),Z7107,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u56 Z2853 56)⟩,⟨⟨Z501,Z5079,Z501,Z501⟩,⟨(R u29 Z1255 29),(R (R (R Z6323 u44 44) u80 80) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z7404 u44 44) u80 80) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5283 u62 62),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1423 60),Z6742,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2338 45),Z7580,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3577⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨Z998,Z5610,Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6946,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u8 Z356 8),(R Z4667 u62 62),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1139,Z5982,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z7160,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2990⟩,⟨⟨Z531,(R Z5138 u32 32),Z531,Z531⟩,⟨Z1335,Z6426,Z1335,Z1335⟩,⟨(R Z2158 u44 44),(R Z7431 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3432⟩,⟨⟨Z745,(R Z5335 u48 48),Z745,Z745⟩,⟨Z1460,Z6793,Z1460,Z1460⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7637,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5406 u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z6826,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4306 u62 62),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1025,(R (R Z5685 u62 62) u103 103),Z1025,Z1025⟩,⟨Z1761,(R (R Z7016 u44 44) u108 108),Z1761,Z1761⟩,(R u56 Z2750 56)⟩,⟨⟨(R u8 Z378 8),(R Z4989 u62 62),(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1181,Z6078,Z1181,Z1181⟩,⟨Z1956,(R (R Z7265 u44 44) u108 108),Z1956,Z1956⟩,(R u60 Z3054 60)⟩,⟨⟨Z566,Z5193,Z566,Z566⟩,⟨Z1374,Z6570,Z1374,Z1374⟩,⟨Z2232,Z7489,Z2232,Z2232⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R (R Z5483 u48 48) u103 103),Z933,Z933⟩,⟨(R u93 Z1536 93),Z6857,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2551 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,(R Z4416 u62 62),Z281,Z281⟩,⟨Z1041,(R Z5756 u48 48),Z1041,Z1041⟩,⟨(R Z1817 u103 103),(R Z7077 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z2828 127)⟩,⟨⟨Z482,(R (R Z5049 u48 48) u62 62),Z482,Z482⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6186,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1999,(R (R Z7336 u44 44) u108 108),Z1999,Z1999⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5245 u62 62),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1407,Z6723,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z7533,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z5560 u103 103),Z985,Z985⟩,⟨Z1637,Z6927,Z1637,Z1637⟩,⟨Z2600,Z7809,Z2600,Z2600⟩⟩,⟨⟨Z320,(R (R Z4546 u32 32) u62 62),Z320,Z320⟩,⟨Z1119,(R (R Z5826 u62 62) u103 103),Z1119,Z1119⟩,⟨Z1848,Z7114,Z1848,Z1848⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨Z507,(R Z5091 u32 32),Z507,Z507⟩,⟨(R u93 Z1292 93),Z6358,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z7412 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3352⟩,⟨⟨Z693,(R Z5296 u62 62),Z693,Z693⟩,⟨(R u60 Z1433 60),Z6758,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2359 109),Z7597,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4234 u48 48),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1002,(R Z5620 u48 48),Z1002,Z1002⟩,⟨Z1712,Z6953,Z1712,Z1712⟩,Z2670⟩,⟨⟨(R u8 Z360 8),Z4904,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1144,Z5998,Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R Z7191 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2994 u124 124)⟩,⟨⟨Z544,(R (R Z5146 u32 32) u62 62),Z544,Z544⟩,⟨Z1343,Z6454,Z1343,Z1343⟩,⟨Z2172,(R Z7438 u80 80),Z2172,Z2172⟩,Z3437⟩,⟨⟨Z750,(R Z5350 u62 62),Z750,Z750⟩,⟨(R Z1464 u124 124),Z6800,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7653 u44 44) u108 108),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z774 u80 80),(R Z5366 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1474 29),Z6810,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z7667 u44 44) u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z177,Z4254,Z177,Z177⟩,⟨Z1007,(R Z5641 u62 62),Z1007,Z1007⟩,⟨Z1736,(R (R Z6975 u44 44) u108 108),Z1736,Z1736⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u8 Z365 8),(R Z4932 u48 48),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1154,Z6030,Z1154,Z1154⟩,⟨Z1931,(R (R Z7208 u44 44) u108 108),Z1931,Z1931⟩,Z2999⟩,⟨⟨Z550,(R Z5157 u103 103),Z550,Z550⟩,⟨Z1349,Z6474,Z1349,Z1349⟩,⟨(R Z2185 u108 108),(R Z7447 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z5434,Z908,Z908⟩,⟨(R u29 Z1506 29),Z6839,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),Z7733,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,(R (R Z5715 u32 32) u62 62),Z1030,Z1030⟩,⟨Z1773,Z7028,Z1773,Z1773⟩,Z2778⟩,⟨⟨(R u65 Z440 65),(R Z5005 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,Z6114,Z1193,Z1193⟩,⟨Z1967,Z7281,Z1967,Z1967⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z576,(R Z5200 u103 103),Z576,Z576⟩,⟨Z1385,Z6606,Z1385,Z1385⟩,⟨(R Z2239 u108 108),Z7495,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4114 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5501 u48 48) u62 62),Z958,Z958⟩,⟨(R u29 Z1567 29),(R (R Z6864 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z7773,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4462 u62 62),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),(R Z5772 u62 62),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z7083,Z1824,Z1824⟩,(R u56 Z2844 56)⟩,⟨⟨Z491,Z5064,Z491,Z491⟩,⟨Z1238,(R Z6298 u80 80),Z1238,Z1238⟩,⟨(R u8 Z2034 8),(R (R Z7363 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3317⟩,⟨⟨Z618,(R (R Z5260 u32 32) u103 103),Z618,Z618⟩,⟨Z1412,(R Z6733 u80 80),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z7552,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4183 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R (R Z5579 u48 48) u62 62),Z991,Z991⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6938 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4616 u62 62),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1128,Z5907,Z1128,Z1128⟩,⟨Z1857,(R (R Z7138 u44 44) u108 108),Z1857,Z1857⟩,(R u113 Z2933 113)⟩,⟨⟨Z512,(R Z5113 u62 62),Z512,Z512⟩,⟨Z1321,Z6386,Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z7423 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3393⟩,⟨⟨(R Z718 u80 80),(R Z5316 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,(R Z6781 u80 80),Z1444,Z1444⟩,⟨(R u109 Z2364 109),Z7609,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z782 8),(R Z5380 u62 62),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1483 29),Z6815,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),(R (R Z7671 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z4268,Z187,Z187⟩,⟨Z1015,(R (R Z5655 u32 32) u103 103),Z1015,Z1015⟩,⟨Z1751,(R (R Z6985 u44 44) u108 108),Z1751,Z1751⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z369 8),(R Z4950 u62 62),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1169,Z6050,Z1169,Z1169⟩,⟨Z1945,Z7235,Z1945,Z1945⟩,(R u127 Z3038 127)⟩,⟨⟨Z559,(R (R Z5167 u48 48) u103 103),Z559,Z559⟩,⟨Z1356,Z6510,Z1356,Z1356⟩,⟨Z2209,(R Z7459 u80 80),Z2209,Z2209⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R (R Z5459 u32 32) u48 48),Z923,Z923⟩,⟨(R u93 Z1529 93),Z6843,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4350 u48 48),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1034,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1034,Z1034⟩,⟨Z1789,(R Z7069 u80 80),Z1789,Z1789⟩,(R Z2782 u120 120)⟩,⟨⟨Z455,(R Z5019 u62 62),Z455,Z455⟩,⟨Z1200,Z6130,Z1200,Z1200⟩,⟨Z1975,(R Z7296 u80 80),Z1975,Z1975⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z588 u44 44),(R Z5217 u48 48),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1390,(R (R Z6642 u44 44) u108 108),Z1390,Z1390⟩,⟨(R u45 Z2299 45),(R (R Z7505 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3512⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,⟨Z967,(R Z5530 u62 62),Z967,Z967⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6887,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2578 49),(R (R Z7779 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,(R Z4508 u62 62),Z298,Z298⟩,⟨Z1095,(R (R Z5794 u62 62) u103 103),Z1095,Z1095⟩,⟨Z1831,Z7095,Z1831,Z1831⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z498,Z5075,Z498,Z498⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6314 u80 80),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z7398 u80 80),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5272 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1417 60),Z6738,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,(R (R Z7571 u44 44) u108 108),Z2329,Z2329⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R Z5601 u32 32),Z995,Z995⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6942 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4643 u62 62) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1135,(R Z5970 u80 80),Z1135,Z1135⟩,⟨(R Z1866 u108 108),(R (R Z7152 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2978⟩,⟨⟨Z519,(R Z5125 u62 62),Z519,Z519⟩,⟨Z1329,Z6414,Z1329,Z1329⟩,⟨Z2136,(R (R (R Z7427 u44 44) u80 80) u108 108),Z2136,Z2136⟩,Z3399⟩,⟨⟨Z722,(R Z5325 u62 62),Z722,Z722⟩,⟨Z1451,(R Z6787 u80 80),Z1451,Z1451⟩,⟨(R u45 Z2395 45),Z7620,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z6822 u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4292,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1022,(R Z5670 u62 62),Z1022,Z1022⟩,⟨Z1756,Z7001,Z1756,Z1756⟩,(R Z2731 u125 125)⟩,⟨⟨(R u8 Z373 8),(R Z4977 u62 62),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1177,Z6066,Z1177,Z1177⟩,⟨Z1950,(R (R Z7250 u44 44) u108 108),Z1950,Z1950⟩,Z3045⟩,⟨⟨Z563,(R Z5178 u48 48),Z563,Z563⟩,⟨Z1360,Z6546,Z1360,Z1360⟩,⟨(R Z2213 u44 44),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z5474,Z930,Z930⟩,⟨(R u93 Z1533 93),Z6850,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4403 u48 48),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1038,(R (R Z5738 u32 32) u48 48),Z1038,Z1038⟩,⟨(R Z1813 u103 103),(R Z7074 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2787⟩,⟨⟨Z475,(R Z5037 u48 48),Z475,Z475⟩,⟨(R u8 Z1207 8),Z6146,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1994,(R Z7304 u80 80),Z1994,Z1994⟩,(R Z3209 u125 125)⟩,⟨⟨Z594,(R Z5233 u62 62),Z594,Z594⟩,⟨Z1396,Z6717,Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z7517,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4147 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z5549 u62 62),Z979,Z979⟩,⟨(R u93 Z1593 93),Z6896,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4534 u32 32) u48 48),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1114,(R (R Z5809 u48 48) u62 62),Z1114,Z1114⟩,⟨(R Z1844 u44 44),Z7110,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z504,Z5081,Z504,Z504⟩,⟨(R u93 Z1281 93),(R Z6326 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7405 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3337⟩,⟨⟨Z671,(R (R Z5287 u48 48) u103 103),Z671,Z671⟩,⟨Z1427,Z6743,Z1427,Z1427⟩,⟨(R u109 Z2356 109),Z7582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4216,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z999,Z5611,Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6947,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u8 Z357 8),(R Z4687 u62 62),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1140,Z5986,Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R (R Z7181 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2991⟩,⟨⟨Z539,(R (R Z5140 u32 32) u103 103),Z539,Z539⟩,⟨Z1336,Z6430,Z1336,Z1336⟩,⟨(R Z2159 u44 44),(R Z7435 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3433⟩,⟨⟨Z746,(R Z5341 u32 32),Z746,Z746⟩,⟨(R Z1461 u124 124),Z6794,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2412 109),Z7644,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R (R Z5410 u48 48) u62 62),Z883,Z883⟩,⟨(R u93 Z1493 93),(R (R Z6832 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1026,(R Z5691 u62 62),Z1026,Z1026⟩,⟨Z1762,(R (R Z7017 u44 44) u108 108),Z1762,Z1762⟩,Z2768⟩,⟨⟨(R u8 Z379 8),(R Z4991 u32 32),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1184,Z6082,Z1184,Z1184⟩,⟨Z1960,(R (R Z7272 u44 44) u108 108),Z1960,Z1960⟩,(R u60 Z3056 60)⟩,⟨⟨Z567,Z5194,Z567,Z567⟩,⟨Z1381,(R (R Z6574 u44 44) u108 108),Z1381,Z1381⟩,⟨Z2235,Z7490,Z2235,Z2235⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R Z5486 u62 62) u103 103),Z934,Z934⟩,⟨Z1552,Z6858,Z1552,Z1552⟩,⟨(R u113 Z2552 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4432,Z282,Z282⟩,⟨Z1042,(R Z5759 u62 62),Z1042,Z1042⟩,⟨Z1818,(R Z7078 u80 80),Z1818,Z1818⟩,(R u127 Z2831 127)⟩,⟨⟨Z485,Z5057,Z485,Z485⟩,⟨(R u56 (R u8 Z1220 8) 56),Z6194,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2000,Z7337,Z2000,Z2000⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5247 u32 32),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1408,(R (R Z6724 u44 44) u108 108),Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R (R Z7539 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4159 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z5561 u48 48) u103 103),Z986,Z986⟩,⟨Z1643,(R Z6932 u80 80),Z1643,Z1643⟩,⟨(R u113 Z2602 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z326,(R (R Z4547 u32 32) u62 62),Z326,Z326⟩,⟨Z1121,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1121,Z1121⟩,⟨Z1850,Z7115,Z1850,Z1850⟩,(R u56 Z2863 56)⟩,⟨⟨Z508,Z5093,Z508,Z508⟩,⟨(R u93 Z1293 93),Z6362,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),(R Z7414 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3357⟩,⟨⟨Z694,(R Z5298 u48 48),Z694,Z694⟩,⟨(R Z1434 u32 32),Z6761,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2360 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3613⟩⟩,⟨⟨⟨Z161,(R Z4236 u48 48),Z161,Z161⟩,⟨Z1003,(R Z5623 u62 62),Z1003,Z1003⟩,⟨Z1723,Z6956,Z1723,Z1723⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u8 Z361 8),(R Z4910 u32 32),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1145,(R (R Z6002 u44 44) u108 108),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2995 u124 124)⟩,⟨⟨Z545,Z5148,Z545,Z545⟩,⟨Z1344,Z6458,Z1344,Z1344⟩,⟨Z2179,(R Z7439 u80 80),Z2179,Z2179⟩,Z3451⟩,⟨⟨Z767,(R Z5358 u48 48),Z767,Z767⟩,⟨(R u29 Z1468 29),Z6801,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7660 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (R Z5368 u32 32) u48 48),Z776,Z776⟩,⟨(R u29 Z1476 29),(R (R Z6811 u44 44) u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7668 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z181,Z4256,Z181,Z181⟩,⟨Z1008,(R (R Z5645 u48 48) u62 62),Z1008,Z1008⟩,⟨Z1737,Z6976,Z1737,Z1737⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u8 Z366 8),(R Z4935 u62 62),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1155,Z6034,Z1155,Z1155⟩,⟨Z1937,(R (R Z7220 u44 44) u108 108),Z1937,Z1937⟩,(R u60 Z3008 60)⟩,⟨⟨Z551,Z5158,Z551,Z551⟩,⟨Z1353,Z6478,Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R Z7448 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z920,(R Z5438 u48 48),Z920,Z920⟩,⟨(R u29 Z1508 29),Z6840,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z5717 u32 32) u103 103),Z1031,Z1031⟩,⟨Z1774,(R Z7053 u80 80),Z1774,Z1774⟩,Z2779⟩,⟨⟨(R u65 Z441 65),(R (R Z5007 u32 32) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,Z6118,Z1195,Z1195⟩,⟨Z1969,Z7290,Z1969,Z1969⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z577,(R Z5203 u48 48),Z577,Z577⟩,⟨Z1386,Z6614,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z7496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4115 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,(R Z5516 u48 48),Z959,Z959⟩,⟨(R u93 Z1580 93),(R (R Z6866 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4463 u62 62),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1082 93),(R Z5777 u62 62),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z7084,Z1825,Z1825⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z495,(R Z5068 u48 48),Z495,Z495⟩,⟨(R Z1248 u72 72),(R Z6302 u80 80),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u8 Z2037 8),(R (R Z7370 u44 44) u108 108),(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5261 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z6734,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z7554,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4184 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z5587 u32 32),Z992,Z992⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4628 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1132,Z5935,Z1132,Z1132⟩,⟨Z1860,(R (R Z7145 u44 44) u108 108),Z1860,Z1860⟩,(R u113 Z2934 113)⟩,⟨⟨Z515,(R Z5116 u32 32),Z515,Z515⟩,⟨Z1322,Z6402,Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R Z7424 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3394⟩,⟨⟨(R Z719 u80 80),Z5318,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,(R Z6782 u80 80),Z1445,Z1445⟩,⟨(R u109 Z2365 109),(R (R Z7612 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z788 8),(R Z5385 u48 48),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 Z1484 93),Z6818,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z7675,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4272 u32 32),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1018,(R (R Z5658 u32 32) u48 48),Z1018,Z1018⟩,⟨Z1753,Z6987,Z1753,Z1753⟩,(R u113 Z2719 113)⟩,⟨⟨(R u8 Z370 8),(R Z4961 u48 48),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1171,Z6054,Z1171,Z1171⟩,⟨Z1946,(R (R Z7241 u44 44) u108 108),Z1946,Z1946⟩,(R u127 Z3042 127)⟩,⟨⟨Z560,(R (R Z5170 u62 62) u103 103),Z560,Z560⟩,⟨Z1357,Z6534,Z1357,Z1357⟩,⟨(R Z2210 u44 44),(R Z7462 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z5462 u32 32) u62 62),Z924,Z924⟩,⟨(R u93 Z1530 93),Z6845,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z7742,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4352 u48 48),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1035,(R (R (R Z5730 u32 32) u62 62) u103 103),Z1035,Z1035⟩,⟨Z1799,(R Z7070 u80 80),Z1799,Z1799⟩,(R Z2783 u120 120)⟩,⟨⟨Z459,(R Z5027 u62 62),Z459,Z459⟩,⟨Z1201,Z6134,Z1201,Z1201⟩,⟨Z1984,(R Z7298 u80 80),Z1984,Z1984⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R Z590 u44 44),(R Z5220 u62 62),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1393,Z6654,Z1393,Z1393⟩,⟨(R u45 Z2300 45),Z7506,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3527⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨Z969,(R (R Z5534 u32 32) u103 103),Z969,Z969⟩,⟨(R u93 Z1590 93),Z6889,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R (R Z7780 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4519 u32 32),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1107,(R Z5797 u48 48),Z1107,Z1107⟩,⟨Z1834,Z7099,Z1834,Z1834⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z499,Z5076,Z499,Z499⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6318 u80 80),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z7399 u80 80),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5275 u62 62),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1421,Z6740,Z1421,Z1421⟩,⟨(R u45 Z2334 45),Z7572,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4211 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z996,(R (R Z5603 u32 32) u48 48),Z996,Z996⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6943 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z354 8),(R (R Z4644 u62 62) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1137,Z5974,Z1137,Z1137⟩,⟨Z1867,(R (R Z7155 u44 44) u108 108),Z1867,Z1867⟩,Z2979⟩,⟨⟨Z522,(R Z5133 u48 48),Z522,Z522⟩,⟨Z1330,Z6418,Z1330,Z1330⟩,⟨Z2156,(R Z7428 u80 80),Z2156,Z2156⟩,Z3401⟩,⟨⟨Z724,(R Z5329 u32 32),Z724,Z724⟩,⟨Z1453,(R Z6788 u80 80),Z1453,Z1453⟩,⟨(R u45 Z2397 45),Z7635,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5401 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z6823,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4294 u48 48),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1023,(R Z5675 u48 48),Z1023,Z1023⟩,⟨Z1759,(R (R Z7002 u44 44) u108 108),Z1759,Z1759⟩,Z2734⟩,⟨⟨(R u8 Z375 8),(R Z4980 u32 32),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1178,Z6070,Z1178,Z1178⟩,⟨Z1951,(R (R Z7258 u44 44) u108 108),Z1951,Z1951⟩,(R Z3049 u124 124)⟩,⟨⟨Z564,(R Z5181 u62 62),Z564,Z564⟩,⟨Z1368,Z6550,Z1368,Z1368⟩,⟨Z2229,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2229,Z2229⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,(R Z5476 u48 48),Z931,Z931⟩,⟨(R u93 Z1534 93),Z6853,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,(R Z4404 u48 48),Z267,Z267⟩,⟨Z1039,(R (R Z5741 u32 32) u62 62),Z1039,Z1039⟩,⟨(R Z1814 u103 103),(R (R (R Z7075 u44 44) u80 80) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2794 56)⟩,⟨⟨Z478,(R Z5040 u62 62),Z478,Z478⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6150,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1996,(R Z7305 u80 80),Z1996,Z1996⟩,(R u127 Z3254 127)⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨Z1402,Z6718,Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z7519,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,(R Z5554 u48 48),Z983,Z983⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6902 u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2590 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4535 u32 32) u48 48),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1116,(R (R Z5821 u62 62) u103 103),Z1116,Z1116⟩,⟨Z1845,(R (R Z7111 u44 44) u108 108),Z1845,Z1845⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨Z505,(R Z5083 u48 48),Z505,Z505⟩,⟨(R u93 Z1286 93),Z6350,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7408 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3339⟩,⟨⟨Z682,(R (R Z5290 u62 62) u103 103),Z682,Z682⟩,⟨(R u60 Z1428 60),Z6745,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),Z7583,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4223 u103 103),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1000,(R Z5612 u48 48),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6948,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u8 Z358 8),(R Z4688 u62 62),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1142,Z5990,Z1142,Z1142⟩,⟨Z1871,(R Z7188 u80 80),Z1871,Z1871⟩,Z2992⟩,⟨⟨Z541,(R Z5141 u32 32),Z541,Z541⟩,⟨Z1337,Z6434,Z1337,Z1337⟩,⟨(R Z2162 u44 44),(R Z7436 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3434⟩,⟨⟨Z747,Z5345,Z747,Z747⟩,⟨(R Z1462 u124 124),Z6795,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7645 u44 44) u108 108),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R Z5420 u32 32),Z894,Z894⟩,⟨(R u93 Z1496 93),Z6833,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4316,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1027,(R Z5696 u62 62),Z1027,Z1027⟩,⟨Z1763,(R (R Z7019 u44 44) u108 108),Z1763,Z1763⟩,Z2769⟩,⟨⟨(R u1 Z408 1),(R Z4997 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z6102,Z1187,Z1187⟩,⟨Z1962,(R (R Z7275 u44 44) u108 108),Z1962,Z1962⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z570,Z5195,Z570,Z570⟩,⟨Z1382,Z6582,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z7491,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4091 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5489 u48 48),Z936,Z936⟩,⟨Z1553,Z6859,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,(R Z4439 u103 103),Z290,Z290⟩,⟨(R u29 Z1044 29),(R (R Z5763 u48 48) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R Z7079 u80 80),Z1819,Z1819⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z486,Z5058,Z486,Z486⟩,⟨Z1228,(R Z6234 u80 80),Z1228,Z1228⟩,⟨Z2001,Z7338,Z2001,Z2001⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z615 u108 108),(R Z5253 u48 48),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1409,Z6725,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4170 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5564 u62 62) u103 103),Z988,Z988⟩,⟨(R Z1653 u80 80),(R Z6933 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,(R (R Z4548 u32 32) u62 62),Z340,Z340⟩,⟨Z1122,(R Z5841 u62 62),Z1122,Z1122⟩,⟨Z1851,Z7116,Z1851,Z1851⟩,(R u113 Z2921 113)⟩,⟨⟨Z509,(R Z5097 u48 48),Z509,Z509⟩,⟨Z1304,(R (R Z6374 u44 44) u108 108),Z1304,Z1304⟩,⟨(R u45 Z2090 45),(R Z7415 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3375⟩,⟨⟨Z695,(R Z5301 u62 62),Z695,Z695⟩,⟨Z1440,(R (R Z6772 u44 44) u108 108),Z1440,Z1440⟩,⟨(R u109 Z2361 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩⟩,⟨⟨⟨Z165,(R Z4246 u62 62),Z165,Z165⟩,⟨Z1004,(R (R Z5627 u48 48) u103 103),Z1004,Z1004⟩,⟨Z1729,Z6959,Z1729,Z1729⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u8 Z362 8),(R Z4916 u48 48),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1146,Z6006,Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z7196 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z546,(R Z5149 u103 103),Z546,Z546⟩,⟨Z1345,Z6462,Z1345,Z1345⟩,⟨Z2182,(R Z7440 u80 80),Z2182,Z2182⟩,Z3452⟩,⟨⟨(R Z771 u80 80),(R Z5361 u62 62),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z6803,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7662,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24257 ok24257)
