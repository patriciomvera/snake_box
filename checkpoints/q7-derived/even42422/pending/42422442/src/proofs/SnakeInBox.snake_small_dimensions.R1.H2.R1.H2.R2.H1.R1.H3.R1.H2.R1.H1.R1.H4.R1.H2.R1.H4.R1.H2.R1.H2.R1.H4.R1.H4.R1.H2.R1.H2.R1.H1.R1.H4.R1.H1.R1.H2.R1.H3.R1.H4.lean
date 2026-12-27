import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s23360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810727102260609040) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 9371756724247253647390) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 82472499068936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13429788191944845590572)) (node (node (lf 9740205138888510980100) (lf 864786790463569966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7896071253637961613364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 96766955749396) (lf 14027415693) (lf 14027415693)) (lf 17248985321)) (node (node (lf 3288473613) (lf 1135024762163740739) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 9127813128) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 9445795906519405789222) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178761)) (node (node (lf 118207768879239) (lf 123154966773776) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 1153059504457252902) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 140753327095916) (lf 1990891) (lf 1990891)) (lf 3359055))) (node (node (node (lf 1335435) (lf 734173610880778264) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 7084333445201925619756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 127552476479496) (lf 1663171) (lf 1663171)) (lf 131407344877742)) (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 116560447045686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449665551) (lf 96767089967126) (lf 7449665551) (lf 7449665551)) (lf 70926889558125)) (node (node (lf 936828446616682632) (lf 6715299469142098378768) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573461) (lf 1130533258238197772) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 130853695766576) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 936856480001851419) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 3375457))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 117659287601196) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 101164465455116) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662549)) (node (node (lf 11610988677) (lf 1144014371850010678) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 9298167925027583557696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 9445480653445977653284) (lf 14430150867) (lf 14430150867)) (lf 115457101795695841518534718)) (node (node (lf 117108257235091) (lf 6715389541134645952528) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1130534358286712852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778271) (lf 9445804923614265196600) (lf 778271) (lf 778271)) (lf 3359023)) (node (node (lf 101165338624136) (lf 7379562404179991855128) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548469) (lf 1130534361642156102) (lf 1548469) (lf 1548469)) (lf 7986864231) (lf 3285391))) (node (node (node (lf 4765048839) (lf 963877533244899358) (lf 4765048839) (lf 4765048839)) (node (lf 1044936280432230536) (lf 109962840309806) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147973) (lf 96766553096206) (lf 128106595147973) (lf 128106595147973)) (lf 17114783987)) (node (node (lf 6420178585566483398790) (lf 963880284506996808) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908654132681342992) (lf 138553498501216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497220) (lf 6789194543922755797030) (lf 134154714497220) (lf 134154714497220)) (lf 141304359002305)) (node (node (lf 47830836387863) (lf 7084369458605781860368) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405158271937331224) (lf 1130531060825522212) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17181712592) (lf 134153707094086) (lf 17181712592) (lf 17181712592)) (lf 3277113)) (node (node (lf 122058542669966) (lf 123155503644696) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575607) (lf 1130534363923857512) (lf 12953575607) (lf 12953575607)) (lf 197919140266084) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 864770297789153296) (lf 155659) (lf 155659)) (node (lf 10773348927599370608674) (lf 105563719991326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9445602264933595545776) (lf 7305658325498614562824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980484325)) (node (node (lf 84122371432583) (lf 11677491246) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651620) (lf 109963242962996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027366541) (lf 127553281785876) (lf 14027366541) (lf 14027366541)) (lf 140753999134904)) (node (node (lf 5436219409) (lf 1135030259721961539) (lf 5436219409) (lf 5436219409)) (node (lf 8929043885775664726162) (lf 1130534357481406472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 8781478938181588418608) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326217)) (node (node (lf 100615985488007) (lf 9372080975723843518480) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 1130512369932877872) (lf 516147) (lf 516147)) (node (lf 1990819) (lf 9445804952201567518828) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 783709902542848024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 8264952087519248678956) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986913395)) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 9371954895824997842998) (lf 1433647) (lf 1433647)) (node (lf 12322920488879004368910) (lf 8781478923887937257494) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 114852675792889672121417788)) (node (node (lf 1543675923) (lf 8264825971336519286800) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1130493675953225742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 9445795912016963928112) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 1677893641) (lf 7895990173451506008088) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 16845930564) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 3514795))) (node (node (node (lf 11074117765) (lf 1143997876692082712) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 139649520484396) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453701) (lf 114358605185036) (lf 44535120453701) (lf 44535120453701)) (lf 16980549813)) (node (node (lf 25840603766799) (lf 954868679756505152) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 9372081002112122585152) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 101166076067876) (lf 1744981) (lf 1744981)) (lf 9445881521099734106302)) (node (node (lf 12147957909) (lf 6641611572038928285712) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 1130511268676403222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375)) (lf 3211569)) (node (node (lf 1212556) (lf 9298023787849274884120) (lf 1212556) (lf 1212556)) (node (lf 2072765) (lf 16846028880) (lf 2072765) (lf 2072765)) (lf 6912794663) (lf 3162487))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 3020251147) (lf 117659421818926) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 8781478919489890746382) (lf 128106595147913) (lf 128106595147913)) (lf 17114783959)) (node (node (lf 783713206245908614) (lf 1144024264971190339) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369129474381414416) (lf 138004682096667) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1761367) (lf 101166210285606) (lf 1761367) (lf 1761367)) (lf 17249050849)) (node (node (lf 47830836371463) (lf 9297978747454954586128) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639157) (lf 1130538757407031332) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 127557308317776) (lf 942183) (lf 942183)) (lf 3473723)) (node (node (lf 6509813785) (lf 9372080980121890029592) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 1130537662727225452) (lf 12819292335) (lf 12819292335)) (lf 197919140249672) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 963877532305375248) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 9298113863140357341214) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620096901296) (lf 9445525674049088651272) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1957999)) (node (node (lf 10268778629) (lf 864790088998453300) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 114362766885004) (lf 140747421515796) (lf 114362766885004) (lf 114362766885004)) (lf 2056315)) (node (node (lf 97316511015049) (lf 16913031292) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538930286613) (lf 1130484879725854732) (lf 33538930286613) (lf 33538930286613)) (node (lf 761883) (lf 107763951239216) (lf 761883) (lf 761883)) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 8264852997332330070040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558540946620442) (lf 1153018270220419099) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315726437) (lf 3424599))) (node (node (node (lf 2483101701) (lf 819738699561877528) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 78074720927756) (lf 14295801989) (lf 14295801989)) (lf 16577880275)) (node (node (lf 9887652990688889487364) (lf 1008906383028650038) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 109964048269376) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223377) (lf 114359276273686) (lf 6510223377) (lf 6510223377)) (lf 1153060609606910140)) (node (node (lf 12013723795) (lf 6420178585559972954128) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1130517865209397262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338135) (lf 108863999754296) (lf 6510338135) (lf 6510338135)) (lf 3211559)) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1130537660042870852) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 3342691))) (node (node (node (lf 13221798021) (lf 810734798842003486) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 7822239238048180518958) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 135249326424076) (lf 44535120453641) (lf 44535120453641)) (lf 9298262528114529304756)) (node (node (lf 81604190059559036492267526) (lf 12886237248) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879364) (lf 114360215797796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2105473)) (node (node (lf 12147925125) (lf 95667175669776) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 1130533258909286422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 135253084520516) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 16846258284) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1144001175226966046) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 138550143057966) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 114358739402766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140204310421687)) (node (node (lf 1140973581) (lf 14228414548) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 1130493675550572552) (lf 11879702673) (lf 11879702673)) (node (lf 12617996332616565440534) (lf 9445624769733565399078) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1157564759124213952)) (node (node (lf 84023517546408279848181766) (lf 9298023783451228373008) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 1130512369261789222) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 135253889826896) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 4362280977) (lf 9371720695450234617886) (lf 4362280977) (lf 4362280977)) (node (lf 17114325167) (lf 1153059509289091182) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 138549069316126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9445615746041636225032) (lf 614467) (lf 614467)) (lf 140203773485231)) (node (node (lf 13490069641) (lf 1008905279020490804) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 9371810780636921724982) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747527) (lf 7305658333195195957270) (lf 7449747527) (lf 7449747527)) (lf 2089211)) (node (node (lf 114908697043081) (lf 1144052852273938499) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 1130511268005314572) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 114361021104176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 6715389545532692463640) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1130534360702631992) (lf 2056381) (lf 2056381)) (lf 7852630117) (lf 3391835))) (node (node (node (lf 2483200005) (lf 954846689523949592) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 8265006130714777223212) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 91268860657676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727329169461)) (node (node (lf 1155211) (lf 12214362166) (lf 1155211) (lf 1155211)) (node (lf 61026049777679) (lf 9371900858127027437632) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206673) (lf 134150485868566) (lf 15101206673) (lf 15101206673)) (lf 115457138711704186634747998)) (node (node (lf 46732801155093) (lf 9297870661063897497616) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 1153059502846640142) (lf 65424767508503) (lf 65424767508503)) (node (lf 778327) (lf 130854232637496) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 828746454143238280) (lf 7084369463003828371480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 13288128539) (lf 12953559213) (lf 12953559213)) (lf 7449944167) (lf 3309929))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 828759099600830600) (lf 7822284274044454305838) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 9445831921022773657612) (lf 57729259970569) (lf 57729259970569)) (lf 69826975162455)) (node (node (lf 96216999387271) (lf 1135014321366990912) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 139652204838996) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 134151425392676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 70926889394241)) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 1130500274499485732) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589668560) (lf 8707800060372300988486) (lf 140752589668560) (lf 140752589668560)) (lf 3473719)) (node (node (lf 122606218043535) (lf 8265105198911463276568) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341879) (lf 16846340214) (lf 8523341879) (lf 8523341879)) (lf 16577781927) (lf 3391869))) (node (node (node (lf 40133852209159) (lf 954857684640227372) (lf 40133852209159) (lf 40133852209159)) (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 135249460641806) (lf 1663051) (lf 1663051)) (lf 16577896633)) (node (node (lf 3288473615) (lf 1144030862041055299) (lf 3288473615) (lf 3288473615)) (node (lf 12953460881) (lf 1130511267736879112) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 130853024677926) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 87421443301511) (lf 8265096187314162008080) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 1130534359494672422) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 135255500439656) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 303139) (lf 95668115193886) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 78074452492296) (lf 4362543153) (lf 4362543153)) (lf 16040943787) (lf 734173610343907344))))) (node (node (node (node (node (lf 155653) (lf 819744752043212816) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 100066161770526) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 8781325793804024987656) (lf 106115691389105) (lf 106115691389105)) (lf 1639370194860933164)) (node (node (lf 9740205143286557491204) (lf 954858784151855150) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 105565196386356) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906463941) (lf 101165002326036) (lf 15906463941) (lf 15906463941)) (lf 17248985273)) (node (node (lf 3288473609) (lf 15033720928) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 16845438984) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 9445831935316424818726) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211529)) (node (node (lf 118209782161559) (lf 9371954874934276915216) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581241) (lf 828759092217905179) (lf 1581241) (lf 1581241)) (node (lf 1925315) (lf 135255903092846) (lf 1925315) (lf 1925315)) (lf 3457359))) (node (node (node (lf 1597579) (lf 711652308504789016) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 8264925065921484406828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (lf 139654017663150)) (node (node (lf 9597722763) (lf 1135006070465912884) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 117659958689846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054918) (lf 9076590800270807924758) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 114852675792889672658419804)) (node (node (lf 936845489248256140) (lf 7084234350616960499728) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 1130534357749841932) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 134152230699056) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 1677910025) (lf 9297933715856727310360) (lf 1677910025) (lf 1677910025)) (node (lf 2056371) (lf 936856482887630916) (lf 2056371) (lf 2056371)) (lf 6778560549) (lf 3408225))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 15637733513) (lf 123156845821996) (lf 15637733513) (lf 15637733513)) (node (lf 8486466154191170060422) (lf 107761535320076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662517)) (node (node (lf 1155205) (lf 1144014369366499382) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 9371954901322555981888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 6789194542823244169252) (lf 14295916691) (lf 14295916691)) (lf 141304358953199)) (node (node (lf 12147925139) (lf 7084324422609508073488) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 1130538756333289492) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523603999) (lf 108864805060676) (lf 8523603999) (lf 8523603999)) (lf 3408175)) (node (node (lf 253979) (lf 7822284261949826400280) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 1130538759688732742) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1008895937332641822) (lf 9597689991) (lf 9597689991)) (node (lf 1044936280432214152) (lf 8265096203806836424750) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 110514274869385) (lf 8781442890692871716878) (lf 110514274869385) (lf 110514274869385)) (lf 16577880279)) (node (node (lf 711647915559436422) (lf 13423108168) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369129474381430828) (lf 139653010145376) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112082825364) (lf 96768163708966) (lf 117112082825364) (lf 117112082825364)) (lf 17249067233)) (node (node (lf 47832447000599) (lf 7379517363785671557136) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937314840) (lf 1130533259848810532) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 843877) (lf 135253218738246) (lf 843877) (lf 843877)) (lf 3326265)) (node (node (lf 999903581552427150) (lf 9371954879332323426328) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 1130537662458789992) (lf 12953575599) (lf 12953575599)) (lf 1621353597059760200) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545336029200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 9371810767442782191646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 91268592222216) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127590573)) (node (node (lf 9731907719) (lf 13087653934) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238059478307651596) (lf 116560312827956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906513037) (lf 129752305074196) (lf 15906513037) (lf 15906513037)) (lf 135256306679992)) (node (node (lf 82209907429028706310520840) (lf 1144037461594194016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1482805) (lf 1130537656016338952) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 9002839867066505691184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 118208171532423) (lf 6420178589958019465240) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 1130517867491098672) (lf 516139) (lf 516139)) (lf 1597603) (lf 3473749))) (node (node (node (lf 1089541) (lf 810737553325326360) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 98967589650476) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 140746616209416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986896947)) (node (node (lf 13624270987) (lf 954863182198366262) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 138550679928886) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 107762206408726) (lf 1712209) (lf 1712209)) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1130494775464869902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 9445804919216218685488) (lf 8389402717) (lf 8389402717)) (lf 3260709)) (node (node (lf 3825410069) (lf 8264925054926368129048) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1130531062973005892) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3162467))) (node (node (node (lf 13221601413) (lf 774708756708950046) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 8264952088618760306734) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 127552744914956) (lf 57729259987013) (lf 57729259987013)) (lf 16443547861)) (node (node (lf 2080514063) (lf 1008911880586788928) (lf 2080514063) (lf 2080514063)) (node (lf 131403384971407) (lf 116561655005256) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 107763145932836) (lf 64327135158341) (lf 64327135158341)) (lf 9445881521099733975230)) (node (node (lf 14295441557) (lf 6715398548333900709904) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 1130512368188047382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 129755526299716) (lf 17114587351) (lf 17114587351)) (lf 3244337)) (node (node (lf 1540244) (lf 9371810764144247308312) (lf 1540244) (lf 1540244)) (node (lf 1564735) (lf 1130531063778312272) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3252619))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 7181017131) (lf 9371909855430677545006) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 107761669537806) (lf 128106595131529) (lf 128106595131529)) (lf 17114783927)) (node (node (lf 783713206178758790) (lf 1144024269602144328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702701) (lf 1130481580922486792) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 107763280150566) (lf 65426781003847) (lf 65426781003847)) (lf 17249050817)) (node (node (lf 47832447049751) (lf 7822284257551779889168) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 1153011673150554139) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 129756331606096) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 4362330129) (lf 6420241643651337650206) (lf 4362330129) (lf 4362330129)) (node (lf 12819292319) (lf 1153059509154873452) (lf 12819292319) (lf 12819292319)) (lf 1908967) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 1008895936393117712) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 9371900839435329765406) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 101164197019656) (lf 1597507) (lf 1597507)) (lf 8523735147)) (node (node (lf 110511187370117) (lf 878307492533633076) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332376204) (lf 9445831925420820168724) (lf 129756332376204) (lf 129756332376204)) (lf 1024123)) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 1130493675819008012) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 9445615768031868780592) (lf 778323) (lf 778323)) (lf 3244303)) (node (node (lf 7896026205551489900690) (lf 86871619387416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 1130511270958104632) (lf 1564861) (lf 1564861)) (lf 7852597349) (lf 3473751))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 9297978762848117375020) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 82472767504396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577880243)) (node (node (lf 1206988890263601156) (lf 1008906378532118582) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026184060967) (lf 9371846814931498893376) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750363153) (lf 127553416003606) (lf 53331750363153) (lf 53331750363153)) (lf 1139548161054703804)) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 16845488142) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 114361557975096) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 101715094462613) (lf 7896017195049270280216) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 1130538759554515012) (lf 8389107765) (lf 8389107765)) (lf 16443547813) (lf 3178857))) (node (node (node (lf 1006706695) (lf 819744752982736926) (lf 1006706695) (lf 1006706695)) (node (lf 15637881009) (lf 8264961095818015064110) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 140746884644876) (lf 57729259986953) (lf 57729259986953)) (lf 2023543)) (node (node (lf 87420906365067) (lf 12885450816) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 9372081006510169096264) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544200348022960848916) (lf 127554355527716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 70927023841377)) (node (node (lf 14295408773) (lf 9297942718657935556624) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 1130534358420930582) (lf 1515577) (lf 1515577)) (node (lf 8657838161) (lf 140750642741316) (lf 8657838161) (lf 8657838161)) (lf 3473717)) (node (node (lf 2080563215) (lf 116558433779736) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 16846274670) (lf 8523358271) (lf 8523358271)) (lf 16040911047) (lf 3187075))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 139649654702126) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 127552879132686) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9372058511608756486326)) (node (node (lf 26939175854093) (lf 14227767363) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783057) (lf 1130494775062216712) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 114360350015526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3187075)) (node (node (lf 87421443301523) (lf 9371810759746200797200) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515703) (lf 1130517866820010022) (lf 1515703) (lf 1515703)) (node (lf 1990885) (lf 140751448047696) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 6509764625) (lf 7084333437505344225310) (lf 6509764625) (lf 6509764625)) (node (lf 17114325151) (lf 1130538762775740532) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 3178881)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 108860778528776) (lf 680003) (lf 680003)) (lf 140203773452463)) (node (node (lf 13490135177) (lf 12080930868) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 91269531746326) (lf 5436399631) (lf 5436399631)) (lf 2056435)) (node (node (lf 114910844559501) (lf 5829855753602429288464) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 1130512367516958732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 8781587024572645507120) (lf 1827027) (lf 1827027)) (lf 3359007)) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1130538758749208632) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 3440987))) (node (node (node (lf 4630683653) (lf 963853888912908312) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 105564659515436) (lf 12416589991) (lf 12416589991)) (node (lf 127008023060679) (lf 6789194529629104635916) (lf 127008023060679) (lf 127008023060679)) (lf 13724936101522781798452)) (node (node (lf 9731940485) (lf 13087719478) (lf 9731940485) (lf 9731940485)) (node (lf 91276186993368266130636814) (lf 117660629778496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085524113) (lf 135249997512726) (lf 123709085524113) (lf 123709085524113)) (lf 115457138711704186634747966)) (node (node (lf 10182836929063844724740) (lf 9371657637358869921808) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633258023) (lf 1130494775867523092) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604055) (lf 135252279214136) (lf 8523604055) (lf 8523604055)) (lf 3375405)) (node (node (lf 84122707067016) (lf 8264961083723387158552) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581245) (lf 16845946950) (lf 1581245) (lf 1581245)) (lf 7986815079) (lf 3342697))) (node (node (node (lf 2617368583) (lf 900806791725080606) (lf 2617368583) (lf 2617368583)) (node (lf 1044936280432230564) (lf 8265006131814288850990) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 82472901722126) (lf 57729796874249) (lf 57729796874249)) (lf 69826975031351)) (node (node (lf 96217938927759) (lf 1144019869408149568) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 123159664394326) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262509764628) (lf 135250937036836) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1729453183732547648)) (node (node (lf 17044108140563) (lf 8264952072126085890064) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 1130511269615927332) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101313232) (lf 127556637229126) (lf 15101313232) (lf 15101313232)) (lf 3506487)) (node (node (lf 104464276177038) (lf 117657945423896) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 17180917787) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 11544059948) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925323) (lf 140747018862606) (lf 1925323) (lf 1925323)) (lf 17249001705)) (node (node (lf 44533509398543) (lf 14362632278) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446912544912) (lf 1130512367248523272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653068487) (lf 134151559610406) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 100615985504407) (lf 116557896908816) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 1130537658029604902) (lf 12416622745) (lf 12416622745)) (node (lf 1990887) (lf 130857722298476) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 319523) (lf 7084360459103108497438) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 81372987424776) (lf 70922862534705) (lf 70922862534705)) (lf 1941613) (lf 711647910458277904))))) (node (node (node (node (node (lf 90119) (lf 819734301515366416) (lf 90119) (lf 90119)) (node (lf 29140078338053) (lf 9371765731446508404766) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197695665) (lf 90169080578056) (lf 141300197695665) (lf 141300197695665)) (lf 16980484331)) (node (node (lf 9740205143287027277830) (lf 1008901984982138926) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416781) (lf 9298023803242437673012) (lf 59926672416781) (lf 59926672416781)) (node (lf 13624713357) (lf 107762072190996) (lf 13624713357) (lf 13624713357)) (lf 16443580601)) (node (node (lf 5435957257) (lf 15033172035) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1130531058946473992) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 101166881374256) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260681)) (node (node (lf 100615985488019) (lf 138548129792016) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 828759096714264624) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 140753461313646) (lf 1925283) (lf 1925283)) (lf 3375445))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 95669054717996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (lf 139654017630382)) (node (node (lf 11476770955) (lf 1144013272338382900) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 9445525681745670045718) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 114852675792889672658419772)) (node (node (lf 936845489248256136) (lf 7379382255796850196496) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103915996881045) (lf 1130537656284774412) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 135251742343216) (lf 2056395) (lf 2056395)) (lf 3178789)) (node (node (lf 3825410071) (lf 6715398552731947221016) (lf 3825410071) (lf 3825410071)) (node (lf 2056363) (lf 1130517868833275972) (lf 2056363) (lf 2056363)) (lf 15906709733) (lf 3440993))) (node (node (node (lf 13221568645) (lf 1135014318682636312) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 9298167914032467279916) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575395639430) (lf 108861046964236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549861)) (node (node (lf 1417357) (lf 900825489529700416) (lf 1417357) (lf 1417357)) (node (lf 97318524510351) (lf 138551351017536) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 96768029491236) (lf 14430134419) (lf 14430134419)) (lf 140204310388959)) (node (node (lf 14295408787) (lf 8264916043329066860560) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 1130494776001740822) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 9445624786226239815748) (lf 15101321431) (lf 15101321431)) (lf 3457327)) (node (node (lf 12684796045) (lf 8265006119719660945432) (lf 12684796045) (lf 12684796045)) (node (lf 1548461) (lf 1153059506604736582) (lf 1548461) (lf 1548461)) (lf 7986798663) (lf 3195253))) (node (node (node (lf 10134560903) (lf 1008893184392585246) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 9445525677347623534606) (lf 128107132035271) (lf 128107132035271)) (lf 16577880247)) (node (node (lf 783705509597364358) (lf 13422362691) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369121227842879504) (lf 9372081019704308629600) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134154714497172) (lf 9076590809066900946982) (lf 134154714497172) (lf 134154714497172)) (lf 17249067201)) (node (node (lf 30238650327059) (lf 8264961079325340647440) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 1130534359360454692) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 140750776959046) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 2080579601) (lf 138548666662936) (lf 2080579601) (lf 2080579601)) (node (lf 12953575583) (lf 1130538761970434152) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760200) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 954842291477438480) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 109961766567966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151792) (lf 9445480638052814864392) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16980484269)) (node (node (lf 10268778631) (lf 1144009971319988270) (lf 10268778631) (lf 10268778631)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 130851816718356) (lf 15906414733) (lf 15906414733)) (lf 140753999036600)) (node (node (lf 79724190736521) (lf 16912769148) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 1130538755527983112) (lf 31339638579237) (lf 31339638579237)) (node (lf 761939) (lf 9076626843361478115376) (lf 761939) (lf 761939)) (lf 3244301)) (node (node (lf 118209782210711) (lf 6641539518842936737816) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 16845766704) (lf 516123) (lf 516123)) (lf 8929278100447367282850) (lf 3359063))) (node (node (node (lf 872488965) (lf 810731500307120152) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 9297969755648862617644) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 9445795890026731372552) (lf 14295834821) (lf 14295834821)) (lf 16577896691)) (node (node (lf 909820592747806859) (lf 954870335600754742) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026184060971) (lf 139650191573046) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223433) (lf 108861718052886) (lf 6510223433) (lf 6510223433)) (lf 9445872513900345131196)) (node (node (lf 12013707411) (lf 9371630615761105649680) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1130511268139532302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369941) (lf 9445840948013237714992) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 1130533261996294212) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3195235))) (node (node (node (lf 11074183301) (lf 783715955963707422) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 98967723868206) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 129751768203276) (lf 40136939708425) (lf 40136939708425)) (lf 16443547829)) (node (node (lf 3154255887) (lf 1008911876090257472) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 9445615761434799013924) (lf 64327672045637) (lf 64327672045637)) (lf 9445881521099197104318)) (node (node (lf 117108257235077) (lf 7084333429808762830864) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 16845553686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038111) (lf 130855037943876) (lf 14967038111) (lf 14967038111)) (lf 3375413)) (node (node (lf 1540236) (lf 7896107267041817853976) (lf 1540236) (lf 1540236)) (node (lf 4362592311) (lf 1130533262801600592) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 3277175))) (node (node (node (lf 11208351879) (lf 1134993975838007326) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 123156980039726) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 9445615749340171108366) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577781943)) (node (node (lf 1187857) (lf 963886874261880899) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1130484879457419272) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 9445615762534310641702) (lf 65426780905495) (lf 65426780905495)) (lf 141304224555201)) (node (node (lf 84023517546408279848181778) (lf 8265006115321614434320) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 106115288719513) (lf 1153059504323035172) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 130855843250256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 6509813777) (lf 6641602572536254922782) (lf 6509813777) (lf 6509813777)) (node (lf 17114325175) (lf 1130537662861443182) (lf 17114325175) (lf 17114325175)) (lf 1908965) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 1008885487811190800) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 117658348077086) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 8781478916191355863048) (lf 565315) (lf 565315)) (lf 69826438291503)) (node (node (lf 10268844169) (lf 900818892459933748) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577765) (lf 9372080995515052818484) (lf 130304007577765) (lf 130304007577765)) (node (lf 129755929673868) (lf 90170020102166) (lf 129755929673868) (lf 129755929673868)) (lf 1040507)) (node (node (lf 114910844559503) (lf 17046683715) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864357) (lf 1130494775330652172) (lf 64325255864357) (lf 64325255864357)) (node (lf 778267) (lf 108863462883376) (lf 778267) (lf 778267)) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 9297870665461944008728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 1130512370469748792) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3490135))) (node (node (node (lf 2483134469) (lf 864774695835664408) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 7379562415175108132908) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (lf 2007157)) (node (node (lf 9731940491) (lf 12214255651) (lf 9731940491) (lf 9731940491)) (node (lf 61026184060943) (lf 116561118134336) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 129752439291926) (lf 15101206729) (lf 15101206729)) (lf 2089087)) (node (node (lf 945853788350218387) (lf 8264852992934283558928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772698647) (lf 1130531059349127182) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 127555697705016) (lf 8523620447) (lf 8523620447)) (lf 3260711)) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1153059506470518852) (lf 8389107757) (lf 8389107757)) (lf 15369543845) (lf 3211625))) (node (node (node (lf 1543577607) (lf 819741998096760862) (lf 1543577607) (lf 1543577607)) (node (lf 15637815433) (lf 100067235512366) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 9445795892225754628108) (lf 57729796874309) (lf 57729796874309)) (lf 69826975260759)) (node (node (lf 96216999387275) (lf 13087801408) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 129753378816036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70927023841345)) (node (node (lf 14295670933) (lf 6715425569931664982032) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 1130538756467507222) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695248) (lf 9445831951809099235396) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 9298113859841822457880) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 16375513115) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 3219847))) (node (node (node (lf 13356032135) (lf 783720897659125804) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 9372080992216517935150) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 129751902421006) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17249001717)) (node (node (lf 1140973577) (lf 14228676692) (lf 1140973577) (lf 1140973577)) (node (lf 12953460909) (lf 1130500272620437512) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038389123694614) (lf 127554489745446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195139)) (node (node (lf 100615582834835) (lf 109960827043856) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 16845684774) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 129757942218856) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 6510092313) (lf 7895990176750040891422) (lf 6510092313) (lf 6510092313)) (node (lf 9371810785588483047582) (lf 76974940848136) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906726059) (lf 734170311808974864)))) (node (node (node (node (lf 1597575) (lf 1134986279256612880) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9372080983420424912926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 114358336749576) (lf 1614019) (lf 1614019)) (lf 139654017663206)) (node (node (lf 7379382255801213173892) (lf 12080144436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 9298059833138968330294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747471) (lf 9445480645749396258838) (lf 7449747471) (lf 7449747471)) (lf 2056427)) (node (node (lf 114910844559497) (lf 6420151563962208682000) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 16845471756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 127555160834096) (lf 1827019) (lf 1827019)) (lf 3408159)) (node (node (lf 1677910037) (lf 7822194189957278826520) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 1153022668266995739) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 3490139))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 109962706092076) (lf 11879637129) (lf 11879637129)) (node (lf 1035945575462789314) (lf 96766418878476) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 13724904574675183108148)) (node (node (lf 11611021453) (lf 1135007172595253302) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 9298122889031309770816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329702032) (lf 140747555733526) (lf 123159329702032) (lf 123159329702032)) (lf 115457138711704186634616894)) (node (node (lf 10268876947) (lf 6420241635954756255760) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 16845537300) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 140749837434936) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 101165338640532) (lf 100065759117336) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980123837) (lf 1130531063107223622) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 3195245))) (node (node (node (lf 2617434119) (lf 954849988058832926) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881714614408) (lf 105564793733166) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101424440460528091144) (lf 90169483231246) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 13798732086116386390070)) (node (node (lf 96217938911371) (lf 1144019866924638272) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622097) (lf 138552827412566) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 140748495257636) (lf 117112149942421) (lf 117112149942421)) (lf 17249067261)) (node (node (lf 30238247673875) (lf 98965710602256) (lf 30238247673875) (lf 30238247673875)) (node (lf 1405158271937331252) (lf 1130512369127571492) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17181712606) (lf 129755660517446) (lf 17181712606) (lf 17181712606)) (lf 3178809)) (node (node (lf 122056462221454) (lf 9298122867041077215256) (lf 122056462221454) (lf 122056462221454)) (node (lf 8523341871) (lf 17181925504) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266164902) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 13087637548) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 9297978767246163886132) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663115) (lf 9003083042754686468110) (lf 1663115) (lf 1663115)) (lf 17249001657)) (node (node (lf 1140957193) (lf 14362001475) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1130517864806744072) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 135251071254566) (lf 135804653068439) (lf 135804653068439)) (lf 3482023)) (node (node (lf 118208171548823) (lf 9298113855443775946768) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515701) (lf 1130538757541249062) (lf 1515701) (lf 1515701)) (node (lf 1892547) (lf 134156257230956) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 1351843) (lf 98966650126366) (lf 1351843) (lf 1351843)) (node (lf 8657575993) (lf 6124994647185017716744) (lf 8657575993) (lf 8657575993)) (lf 68726792478765) (lf 783705504496336912))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 8265006123018195828766) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 9445471630853560107016) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127639725)) (node (node (lf 9740205143287027277828) (lf 11678277678) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 9371810779537410097204) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513093) (lf 108861583835156) (lf 15906513093) (lf 15906513093)) (lf 17248886969)) (node (node (lf 44533509398537) (lf 15033983072) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 8707691961886615994416) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 118208171532435) (lf 139647641436176) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515673) (lf 1130511270421233712) (lf 1515673) (lf 1515673)) (node (lf 1990851) (lf 140753863966836) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 1597587) (lf 783715955561054232) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 7084360466799689891884) (lf 12282355879) (lf 12282355879)) (node (lf 11953940559313576148996) (lf 134149546344456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1144045712696983726)) (node (node (lf 13624254603) (lf 864791188510081078) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 9298167919530025418806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054862) (lf 101165136543766) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 114852675792889672658288700)) (node (node (lf 936845489248239752) (lf 7822104113566684741648) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322458773) (lf 1130538755796418572) (lf 134702322458773) (lf 134702322458773)) (node (lf 137453853360330) (lf 140749300564016) (lf 137453853360330) (lf 137453853360330)) (lf 3195173)) (node (node (lf 31337759301641) (lf 7822203197156533583896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065187498) (lf 13153894427) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15638241477) (lf 3490145))) (node (node (node (lf 10000375941) (lf 1144003925751349272) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 9371954890327439704108) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 9445624755439914237964) (lf 1646665) (lf 1646665)) (lf 16980549845)) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 139650862661696) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 9445525689442251440164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445881521099734106334)) (node (node (lf 10268876933) (lf 94567664025616) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418967) (lf 1130500273559961622) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114603743) (lf 114362363281476) (lf 17114603743) (lf 17114603743)) (lf 3178801)) (node (node (lf 12617678988) (lf 105563317338136) (lf 12617678988) (lf 12617678988)) (node (lf 16980091053) (lf 13959299099) (lf 16980091053) (lf 16980091053)) (lf 7986798631) (lf 3277173))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 9371900848231422787630) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 101164599672846) (lf 114912455614601) (lf 114912455614601)) (lf 17114783975)) (node (node (lf 783713206245908618) (lf 13423370312) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1369129474381430800) (lf 139654889193596) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 134154714382484) (lf 9445525690541763067942) (lf 134154714382484) (lf 134154714382484)) (lf 141304358772929)) (node (node (lf 30238650327047) (lf 100065222246416) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107974297) (lf 1130537657895387172) (lf 101717107974297) (lf 101717107974297)) (node (lf 827427) (lf 9445804931310846591046) (lf 827427) (lf 827427)) (lf 3391803)) (node (node (lf 4362330137) (lf 139648178307096) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 1130534364192292972) (lf 17114341567) (lf 17114341567)) (lf 197919140266056) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 963849490866397200) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 116558836432926) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 96766150443016) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1135037413930598572)) (node (node (lf 110511187370119) (lf 819754099167117364) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376260) (lf 134150351650836) (lf 129756332376260) (lf 129756332376260)) (lf 140753864818872)) (node (node (lf 97316511015053) (lf 16912449603) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 1153059502443986952) (lf 64325255864371) (lf 64325255864371)) (node (lf 761931) (lf 9445561724836340236336) (lf 761931) (lf 761931)) (lf 3293453)) (node (node (lf 6715326495144419672198) (lf 7084261376612771282968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 1130533260654116912) (lf 417835) (lf 417835)) (lf 1876069) (lf 3408215))) (node (node (node (lf 1409359877) (lf 819744752580083736) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 8264961094718503436332) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495621) (lf 9445831918823750402056) (lf 13490495621) (lf 13490495621)) (lf 16443662515)) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 8265042170506912530496) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436416017) (lf 9445624760937472376854) (lf 5436416017) (lf 5436416017)) (lf 1153060609606975676)) (node (node (lf 14161191059) (lf 6346391609265000529936) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1130512367651176462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 107764488110136) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 3825410057) (lf 9297942723055982067736) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 1130534361507938372) (lf 8389140541) (lf 8389140541)) (lf 15906676901) (lf 3309923))) (node (node (node (lf 13221666949) (lf 810737553727979550) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 7379517380278345973806) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 130851279847436) (lf 57729796874311) (lf 57729796874311)) (lf 16443416757)) (node (node (lf 3154370575) (lf 12885426211) (lf 3154370575) (lf 3154370575)) (node (lf 7010555477762724118670) (lf 138551887888456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 108862657576996) (lf 64327135043605) (lf 64327135043605)) (lf 9408965512754617893054)) (node (node (lf 117110136316053) (lf 8264925050528321617936) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 1130531059885998102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 134153572876356) (lf 17114587295) (lf 17114587295)) (lf 3391797)) (node (node (lf 12617678988) (lf 109961363914776) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 16846225512) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 3342711))) (node (node (node (lf 13355835527) (lf 1144003926154002462) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 9371954891426951331886) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 108861181181966) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577650871)) (node (node (lf 9346855575561) (lf 1008922871206674499) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460911) (lf 1130485978969063432) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672326) (lf 108862791794726) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17248821441)) (node (node (lf 84023517546404981246148614) (lf 105562780467216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 1130511269750145062) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 134154378182736) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 6510092319) (lf 94568603549726) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 1130538762373087342) (lf 12819226783) (lf 12819226783)) (lf 1908937) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 123155906297886) (lf 15369281669) (lf 15369281669)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 8523735087)) (node (node (lf 110511187435657) (lf 1008905283517022260) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 105565330604086) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332327052) (lf 6494001593950499291158) (lf 129756332327052) (lf 129756332327052)) (lf 2072827)) (node (node (lf 97316510998665) (lf 17047249022) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864341) (lf 1130500272888872972) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 9445624775231123537968) (lf 680011) (lf 680011)) (lf 3277077)) (node (node (lf 7896026205551489900678) (lf 9371657641756916432920) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 16845832248) (lf 1548459) (lf 1548459)) (lf 7047258149) (lf 3359067))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 7822284272944942678060) (lf 11208532105) (lf 11208532105)) (node (lf 5839069255) (lf 9445471633052583362572) (lf 5839069255) (lf 5839069255)) (lf 64329148440629)) (node (node (lf 11610988683) (lf 12215148598) (lf 11610988683) (lf 11610988683)) (node (lf 61026049810471) (lf 9298113881832055013440) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399313) (lf 130851950936086) (lf 14027399313) (lf 14027399313)) (lf 70927023792239)) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 1130534357884059662) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 129754720993336) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 101715094446217) (lf 9371756720948718764056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 1130517868967493702) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 3260777))) (node (node (node (lf 2617319431) (lf 864780749256523806) (lf 2617319431) (lf 2617319431)) (node (lf 15637880969) (lf 9297978763947629002798) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 9445804899425009385484) (lf 44535120437257) (lf 44535120437257)) (lf 69826975260727)) (node (node (lf 87420906365063) (lf 1135012667535679552) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 130852890460196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 70927023611969)) (node (node (lf 7822230218758660702340) (lf 7084360451406527102992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 1130494776941264932) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345490641) (lf 114362497499206) (lf 141302345490641) (lf 141302345490641)) (lf 3424567)) (node (node (lf 105014031999119) (lf 9371900836136794882072) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 16846323828) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 3375485))) (node (node (node (lf 1122313) (lf 864785690951942188) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7084369478396991160372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 130851414065166) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577896681)) (node (node (lf 26939175854089) (lf 1135023662652096579) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 1130504670667014152) (lf 11879686289) (lf 11879686289)) (node (lf 135804116164807) (lf 129753513033766) (lf 135804116164807) (lf 135804116164807)) (lf 3219847)) (node (node (lf 118207768879251) (lf 9371846788543219826704) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 1130531060959739942) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 130857453863016) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 6510092305) (lf 8264925058224903012382) (lf 6510092305) (lf 6510092305)) (node (lf 1581121) (lf 9445363544462503018504) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 684626312694005776)))) (node (node (node (node (lf 1204363) (lf 1143993478645571600) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109418018) (lf 6641611587432091074604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 8707800026287440527368) (lf 1630403) (lf 1630403)) (lf 1144045712696983726)) (node (node (lf 1138699) (lf 13087703092) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 9371846809433940754486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449698375) (lf 6789194535126662774806) (lf 7449698375) (lf 7449698375)) (lf 2072701)) (node (node (lf 792713258540826760) (lf 6641512492847125954576) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 1130531059214909452) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 129754184122416) (lf 2056415) (lf 2056415)) (lf 3440927)) (node (node (lf 13745439023113) (lf 8264916047727113371672) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 1130512371275055172) (lf 2056383) (lf 2056383)) (lf 7852564549) (lf 3318163))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 8265096202707324796972) (lf 15637815463) (lf 15637815463)) (node (lf 963880284776317062) (lf 9445525676248111906828) (lf 963880284776317062) (lf 963880284776317062)) (lf 16980549875)) (node (node (lf 1187981) (lf 1135007169977540662) (lf 1187981) (lf 1187981)) (node (lf 91277957880799342247591950) (lf 123158187999296) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 91270471270436) (lf 5839167571) (lf 5839167571)) (lf 115457138711704186097745982)) (node (node (lf 99516071190675) (lf 6641602564839673528336) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 1130531059751780372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1040479) (lf 9445795916415010439224) (lf 1040479) (lf 1040479)) (lf 3457325)) (node (node (lf 101165338640520) (lf 9371765728147973521432) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 1130533262130511942) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3244397))) (node (node (node (lf 4764917767) (lf 963857187447791646) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279761125512) (lf 9298023799943902789678) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614661) (lf 91268994875406) (lf 114912455614661) (lf 114912455614661)) (lf 13798700558169410289718)) (node (node (lf 96217938911367) (lf 954873077803057219) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416605713) (lf 139652339056726) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 9445804912619148918820) (lf 134704470204565) (lf 134704470204565)) (lf 141304359002337)) (node (node (lf 30238650343447) (lf 9297969740255699828752) (lf 30238650343447) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 16845668388) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 140752589668560) (lf 130855172161606) (lf 140752589668560) (lf 140752589668560)) (lf 3211577)) (node (node (lf 122058542669974) (lf 9371909843336049639448) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523341855) (lf 1130533264412213352) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 1135001675037114412) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 9371765743541136310324) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027415749) (lf 6789194534027151147028) (lf 14027415749) (lf 14027415749)) (lf 16577798329)) (node (node (lf 26939175837705) (lf 14362894422) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 9127026696) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 140748629475366) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 100615582834823) (lf 117657408552976) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 1153012772662198299) (lf 12416622745) (lf 12416622745)) (node (lf 1892515) (lf 135255768875116) (lf 1892515) (lf 1892515)) (lf 3457353)) (node (node (lf 1368227) (lf 9297969747952281223198) (lf 1368227) (lf 1368227)) (node (lf 8657575985) (lf 7305586267904576503816) (lf 8657575985) (lf 8657575985)) (lf 68726792429613) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p23360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4be0978526885310542144ebb83f6088a749c1fb0b7e3a4a75cc0ef0101388e0fd8e229c9b16fc73f40a7814e149a71bc5f31c6d1c263848e4d0bc53ade72687089d6b1c0403f44f789f613da39cc7390ada1dbc3d84eb3883e01cc27f8442834301740d04eb18b9e110620f806908813a7e02b85c71d3d3abe0d683171d591ef63ea87bc9d5b0cdc70780869d0b1d1c17242e783f60b9a3e9c72f0fa61d7474247658fce1d941c84eab8bda163273fc1fb1cfd3aa62c086209d4f0cd47404ea580820272751c5ef01393a8620f85cf08d2110274fc0870c521f3e32f87cf0e713a76337834e9d3719bc2834433883a10ca74cc5710c413a5e290851d0a010b9e11082e70e8f1d1c3974e95872e0b3a2b3c5670ac63a4e19a8222810f07ec043416f8be2180a094c12902dd3a4615480e49d1f121429344f789ee149a746c1af01093a2e330858c8f9f1dbc3e747ad8faa1eb42b647c98fa61f22087c0a3021e0392719c1fb00ae021e2e38e32810b021400080869d13105401984289d0f17cc3104df7836637da742c3f906c109d613a83a69d0707ec2e3833d04453a060fd85c9044539fe15882209cfb0fcc3ddc54f03bd0a5e3dd8738851f0a5c14783a69cf716442f24e799c321eca711c2b30441142620f84631c45141e283851b0a11379e03a8de69cef130428247ab883a1eaa001c05502de000c0414e6b867a39aa3ddc76f0f76178273ac5c509da10e2739ce6100b21c1e3dc808306a31e7c383434f869e0e6c1a84e1183f23842735c1fb1cd539c60fd8337044638ac2f347cb83f60ac4110871381a21ccc3e587129cdf0044006818e9cdb07ec1108701010539ae2df805d044510f620f843c834307ec09481a1066a088c0b787350e331f0438c433180de1102197c331072a0cba734c5450ab5399e0a584e4832f0ebc1d583ad1459064e0cb801903251b2633586c89ccb007c05c8da48fbf1f7c39fc7c30e7d398e0e4812b1b4939862de85e49cbf099c1604e5d8b6a086272dc1350051396626e85269caf0e4c72ac54903c1394e1f483489ca304ac0c84e4f8d3203a26ccc2c10d2a3662726c76f0f75392e2d68dd0841707e401a82870415392609581569c8f0f947214e4581460392070c0a301c1387617f83911c3a1f5a099c1330a4d390e72189e103da264a721c1e503e6285a720c6ef0ac138fe71f89c703ca282271fc1f103d6264a137c0e504de028c1524e3d8706103a503cabf138b07c44f047798fe21db61c887790ed926461a087eb0eaf1f443ab498f940e26440fb81ed131d2646503899103d62712503c1e503e607c45034e3b8a92156a3e2c7d50f8938e605180e29c6f1b0c30e4e35840209bc0144e33866e088a718c01b0b1938be20b806108711f1e3e087c68e03188c3804e2d81021c9e39387d50e051d2e3e5874a9c57188c3d947478fa61d1a714c45b089e2bea713c4d11c4b1f743c4c7d10f11388e02284329c43163434d86310a4d387e1c887711c3b1f9c3b24e1b879e1002213c415084d38663e9877c800b00140584e17956228340f389ce9c2b07e410546a58d261a92351c6930d45384e20a859508aa109a708c3130b2e00e41064e0f86be383639787d30eb9382e0ef83f307de03a2366c54f07e61b326d0c3eb1b411ac634c83e70a8e1b9c36585d1077a1ac42f984109c0f151c7034e098a521552703c6990dce0f9c36646f78df61c7a316cabf15c61b5457044118d2e1abc358862d0b561632207c4110726103a37ac00b0dee1bd2222c0730889371e3f287a085db0bb46e34445883e13fc2eb84449c0b165c10546c987da1b22701c5b90bcd3806180834a9bff013c0ab4dfd9be21d7a6fdc7d30f6537e613c82fa9bef04ac0ca46cf8d321b3a3b0c7c10ec137d6260852688c311846f74df3966e149a6f8c7d50e4d37be2e78de89bdb04b41d34deb883e10fa6f4c41f0881379e20f8de69b3f129437e87208f07367c3c142318d3208c42ea85d90d9d379e2ed84409bcb07fc1184de3896a156a6f0c3c51b15377e0a98145005105360a0814d0051377620f84449bb7107c2ed84449bb307fc2ed82308dbb1b8c37286dd15811c363e5870c8f031f9c3c047178f821c5a3dfc7cb0f7d1e5634b86b08ef71f543bd478d8fce1e3237ec6fd0f051cf63ed873c8f231ea43ca46fb8df61e423adc7950f521d6a6ebc3bb039937560be81be8d931a643644dd3879207326e8c5f30c1d37161778dc49b9f1d443e887dc9b9b15ec2c0861c9b9715bc2b8861c9b931f943eb4dc78772101a6e2c381080d370e06181cc9b83080410183a69b7f25d416f8a3c9b7b11f42934dbb872e0b426dcc697078e18343594da3879a368a6dbcdad080136d606f81e0826704cc0ef474f8fb61d3a6d9c4210846149a6d8c4bf09a936be25f84f29b5b1f643b94dab878236a60a481ca9b4f25d40f58a0c9b4b07340e483c102ad368e17f83409b4305ec0ef47ab8b6210ca312c7250c471f4c39740e98c4615e431240e781ce005c07447778fe2100437fc6ff0eed1bce37987ab0ad936666cc86be9b3f1f0c3f64d9d811a05fc0df4d9b858236663f687458f861d123a0c7e70e81365e09580289b2b130427247d98fb61f6238dc7e70e35364e3f787238f521c8a3f2c7e70fc936461bb83b7080d363e0628d8d878a07326c5c14b0395) (q (ReplayFast.packedGroup 6 0xf8c7ddc3bb1f730e14377840a9f370e147cd4fb7877a1e527afc3bb0da23d7a7d4c54307be196c7d44fb58dce3ec27c1cf830fb93ece1ef85430d7d3ec62a3855c8dc30f9c370840a85e70f8c17984069f5f05240e34fad819e318a7d5c2d7081918c631884c69f5305ac3608d9303a93e965068fa50dde2b340f489ce9f4f1d9439d82889f4b28344e781e51f473cc44ba4fa186f2102a798c3831e613e7e33586ca9f3b0eec7a54f9b8776102a7ccc5b30b5e1aca7cbc0bf1bad3e56177840c9f270f243ca4f918a8e3e3e371855c9f1b0f246c5427b871e09ec18d4f8b8cfa141a7c4c6391b9d3e1e2d9868a9f0b10041c4831c9e831ba47a04f838f1213527c0c22d1ca53dfe1e986bc8beb0f842fa4e71870a39c27bec3b30c721a9a7bdc79109e53de61dc82991ead3dde25c855a9eeb14742494f73892612447b8c5ad08653dbe3b587e09edb36dc3534f6b83de2b327b4c75b06811b7e2a386df0ab93d9e6c681cb008e02dc09e80289b9f0ecc6e786a69ecb1d5c38f4f2b878a3caa7b1c4c302693d4e2a08f529ec30e0404681be9ebf0e1420542999ba60a643ca4f5d841e0caa7adc4c10a05183630687949eb33b442494f57870a103a7aac7e10ede15527a9c0cf03a93d461f386e508193d3e1f0836f080d3d362a48da08ef31a5432d82ff0ef13d2e1f0836f08153cd61f78f349e93175c21e4f478c2e1afa6cfc54102d610dc6cf81d49b9f373c18e44a78d7e1e0c25343a187420a7a7a2c4c109c13d0e1ce829e82ab05540e54f418c921aba268c78909a1191e32386ae8ef31de43604f3f85e60f8c2064f3d8a7e10dc32d84bf09dd3cee32d86bc9e731bbc2ae4f378a8a157279ac0db1ca93cce1c08f3185f2103a797c2f90dde38f23c8c7910fdd11062eb84409e5b31cc0e98cb29e5702f40e64c99844e0b3a604c0731bd52ffe1f0836d08152ff664c8bff00c2017c5fe4bff9932302402e8bfe9933015402b805919313ca62d18f069ca306c472847db923a033c48d446988d21f6a6fecf0b062a37f207bc05301ee01fa6cbc06b1b2d3c9e2e482209e4b04b41844de580da3792791c0fd01093c8616087450ecd3b660378dfa899f133c76c4f1f80661f32707c7a9066a383a78ec4e908793c6e3b2873b05153aa62bd8ea88e1316d43844f198b420c6403f872704193c5e2a681e08c5f18bc1844f158f1e13ba789c5971e0d0b1e2de84530062165c163427784ee0e9a2fcc5f904ed3c4601980829d7300b40298eb88e13014421942c78e120202087c2c7021d3c3e15c8e749d5f013c7574e238b86388a230c07508c13c2e18a8f0a9e1b168c21344658b9e1192785c5a104193c261068dfd9bfa0d7a232c46506613c1e01a82811c293c1601d831304193c0e02e83351d753c063c485189df700f42258efb04193bfe0bb81349dfb0fe41734efb9be21ed47304ef98a36156a77bc3131c2237f41b142e780b60ac42df82e69deb3844779cdf10f6a1782750c0691d410a9e19a82a69de30f040e54edd807a165c2f187b50ef6109a748c6231d223a0400f8edc9d23172403086231d2208826f2c2cd0baa3792777c63f0b1917d61b6840685230a44052c5f501493bb63b487a2814b029413b4eeb87ca1032774c5cb1d0d3b9e27081569dcb0e5c0e64e9380ba3a4a771c5d31bb93b861f98edf8a9e078276ec33303293b6e2c985e49db3167c2144ed78776072a76ac3e503b53b4e18181349da314742ad45e986ea0d3a2f3c5e90ac6179a767c54903b93abe26f87aa9d5b01a46f547db80d21f6a753c54f03c53a7e23e80ac9c0b38146684e4d80b6393273ac5bf044139ce05a80289ce31bbc2074e6d8dc61582702cccf0892332a6dac5910bc1368e340840e8fcf176c22147db8b9e110a3e5c05b0f951f562df8e708fa3015c73647cd88a639ca3e1c0571d5908c60ff82308f830cdc74f47b180ae3aba2b3c05d0acd1ebe20b8e748f53018475347a783f23812358c6b11c0d1aae34986aa841307e4104420d83f20832215c41508551e7e1aa8da283ab070c0ea422583f6089210ec1fb043910e620b8438844307ec110421f83f6087a3cec3ef1b691aee34a86ba8d831a5436046bd8d2a1af235cc6950d711a9e34986a68d531a4c35446bf8d2a1afa3b5c7a90ed51dbe3d487a68ec71dbc3b1400b8f3e002a387c79f0e1d1dfe3e1877e8e2b1f0c38a47518fa21d423b4c7db0ed11be63ed86f88f2f1f9c3cb47558fce1d523cdc7c10f991c2e3ea870a8adb1ec42b647998f5e15b228cc79b0a311e5e3cb85188ed71e7428c47698f3214621c8c76b07211d9e3b483908df31d9c1c8400b8df2002a766c5810c1d3b2e2e9843c9d0301847404331883e0cc272ec1fd1cb9082e2ce820a85db0f8c1764277840209da363c6990d8d1b2e34c86ca843307f410c46af8d2e1aba356c6970d59110e20f84428613080c18444c78846131a359c6970d653ace2eb8eb28d9b1a643664dd980ea3762764c3a1073a0d2a763c17300510a9e2ca82238b7e07ec715822285430a841cb82a69d8b16fc2f1477d8a320e443be879c9d87175c6f4443f883e13a421f4dfb8ba637a2397c5bd0e5e37ec730477d8f521daa397c1fb082e1cbc3be822308720ccc27481949d830fdc1b14e2b9c56179275fc7a30f0f1f6c3c34ebd83fe097a6edc0751bb5) (ReplayFast.packedGroup 6 0x3f4a161c3d90cb6264479d42bf85860e2c15f508f8c6a1a22325c64b0b19408e28e849089c3108c20e84e08c331864811508d865a013419542d385a60b440368e38a11709cc05c8e9ea11309fc3525027a04e2afa7c0c1891f01421e31686f11a1d3d962d5860e8fbf1f7c3524c3b9a0e330c1438c3a8d833d9419f464d8b5e183a321c65b0d8108be180864d0c8608ba13ac69d04e915e62bc860ea10b06240c280288bf30fcc82345f3801a0392054c0a90bf110467c984110be61b326d8c3c11b61420e10d8348a06719941e08dab1b8639948198ef09f3f0fb47cf46ab876a0a2c3ef86aaa103192450643918e460e42567cacf0e752b2e29f8aca814b02941d3507f84360d2a83ec5ed04bd0af61ee874105792b3e3a083dd019a2b3a83dc3e503c141e63688f6aa0ef0f541ee8aa8a0eb0b6c52150638b96418a253c53f094d41ce0bf8f8088231a5c80986cd0a9e17442084f439e861022838c57d0b061872837c3e5081541b62ea861ea0d7147405b80aca0d30c041a4506783be01ac0f050658fae1f9479d4e459c8a076a831c5cd0d9d418601f809ca0bf018c722431f863e0e9a82ece8704dd416e0d38c2aa0b30c04335834aa0af17bc12f505580ca0652829c3e7081541466c98fb28c9f19ac80942318a9e0fcc118432f875e1a9a0a7c64f029e0cba827c5fb051510466d984108c370fc42a78db30b1a40ec30d82d49e8f14fc7a3504d8096138a81ac06300d606ea290c52109291456101903484e31a7413883a6857b145415e4ec782f23b1a76fc3f3018e3b7a825c1731ec5412625784370949399e2608e66a077037c81d4db182a236c2823c1e1014640aa822cd071a1e1a8468550438a9e3682820c1e1015240aa81fc14302a200a24fbc3cf07a227da81ec47d205508c6118806d1dbd3a662b78e98a0770374014503988ea121c239413383be04cc0ca5037920e240c2c65035860600a20aac3c102aa370c0e5879d1cca40ce0a18028a0630f3c1e68a52a05f1efc394502d819a032c4fb502b83be078403580e4a053007c0ca442d885a123a813c2df148540962a783f30d9d408e30d858ca043031c0f050198c221b32332c3c102a908be2c68665045e0d2a332c6650cda16326cfc3d71b3d3c6601c8f189ff7015c7fd427b876209ea77dc5a31df539960078e64a01714c46d74ff18b42402a7e3c2dd1fe13efe2608fc69ed714fc7b54299878e0a62787c0571e1d39fe02d8e7e9efb150c80c4f3b87b23cea793c3c31f7d043e036810e9e1b00f47864e5d80c23c9a728c52d1ef91b861de86e0899f00ec26747af80ca394202fc05f0f5d1f9e1f28e548c5f0eec6c5429b8b5e0a6a190c3210c5d01d603a87e680a3014472e501f87ca3f5a80ec5490ab9406e0e581cd0146377a80cc3df0d79394e1138e529e7714ec79d50178a8e0fb43654f67878a3d9a80ac0bf1f991aee58e85268a2b1f9435f86bb0a2a0cec3b24c9987d23262809c54f07e61b2a808c17b07d60d227dfc6490d593d761de83e51f7d3a2e0f0876687430efc1be820f07423d72333c6671d153a9e1f98ea68537012414d82188907120c2934fdb8a7212fc7ed84f08c5f04b43174e7580ae39d2758c46b1d61403e032812b03620652806c5d30c39402e18c820ca01300346f44e2b9c560882803c61d0cd23d22111c3350445401603580eaa00700f42d18e14a0030fe446a4e31803a38c2782c5a31e093ffe1548220884f16542134ffd8ba218827fdc2b1034e0cd407b8701043938b67168e149ff3015c04042e59e261d241724ff785662952742c2b31d0a388a7fac6690a01231e1fd88c68cdf0dd40c1866f069918fe31f86ae9d6b015c75a8e229fe725444b78ff185b2251a7f7c6251c453f8e0268fe2858f01641634e378ba238da7f6c05908713fae0fe81ff04b503ce05080f301613fa62258e608e9337c43a4412980aa067c0944fe78846107c28145f78d3a17dc2934fe59ba6011c6d4418b830e062c0144fe3864e3f4a7b5c267019a3daa7f0c3eb0a9a06340ef446f88ee11bc2e78ddc9fbf0fac0bd81da9fbb15340be81dc9fb712947ecc6fd0f253f5e2a6817d03bd3dae16d8e2587ba185c6cc4e1787d606240ed4db18186073a6d3c52d0c721aac7128db0941b0f2435747678ece385c3b38a0d1b4e3dac5584fcb875a0b647e54fd58b56183c2c086509fa716cc10c4fd187e23f3e334854b0d953f360a581c89f5f0f047d74fcb84ce0a2a6d3c7671b4e2ac27e4c227069d3f1e0a584e29b4f3dcc6d34fc5844e3b241684f738972156c28e80bf1ee607227b7cf6f1ef93f0e0c081be9ee7051c0a58f729f4b1fac35e4fa3829236a270ec0bf1ba536a61e481ca9b370f246e9848b0f292b3e30b82c0959b02fc0e44acb8c2e366c36047679b1e28347d28a3d0ece2a241db8da88ecf2b343778acd07620e040e18f33081e0b5c177897514c203241ed82670776362c6eb8fb517fe2b2c0e580af15a22a6c09b86950a860bfc78d876507221d9c2fd874d0e461d147db81d505762b3c19a863906392b3656681ed1c3a1b4479989749c3b2b341dd81ed070238744ba8ad105f20f9c2034e1d959a0eec0f681c30d2a0f7c6e283b112ea3e8c53082f90dd6362c13385f5159e2b2c54d852b1c3a3df27e0c4c502693efe1c286eb081537161f18dc49f7b))) (q (ReplayFast.packedGroup 6 0x3c0a841ccd51a6e35f483ec03d1e15045e08e811719a235ac1058c48a0df10dc60d5069862a353a82ec6d7152541660f78a188ab3146c2ac5053876e0e6c204504b823a103a822ccd90d4233727a1ccff0d4233ea1dcc3b91e85410622681a71aca3acc65e46ad877a1ab281fc6ed0d5d40be17f90a2a0530d5420046478dd6191a813c5cf08793e0e72886391f053ff61ef81d49fe30da482c460b878e182a1c5c3d707153f2e1b890829e8f0eec8374f1b8282412a748c3dd1e8d00e601c8ff08e5f0184397477980d63a423a1c3d90ef1199e3338c5f18ee0acc63046678e86199c6714e9b876a1a9a410c1f5104119060f786408607060c74d414f86fe053a09fc13f060524ee29a853712750fd61fa83a68bb7176c2c64ebd9d6a305c75e8c20888715bc221439b87360e4c1954effa07e072a300d02f0c013ad675a8d49089a356a764ceb5182e3af62258c1a9d6b114c22c8d42860713141814e5b8b4e10ca55bc52b0a522ada67ccca71a760cf4674451587821454196832b03fa40fa64cc1fd1d79263e0fe898e86070c0c77f4acfa04a0fcc75981de940f0e4c367498f83fe0962497cd571ad2114c60e491b836e06d472d483380d601b48344743856a0ac467c466785723482325c0bf039919060f488328c6718cc4f582dd125d18ce16c82df126117ce61e8287198916be07f8eb4891f341467482b31a7110462a8898f082207a40fa89328823246c0f78922877f14c42774017802e40a21c5c53d02d607521a3c6410c9502a60548eea8427372435440918122084a116c17f045a0d3a048c34701220e1472142138122084a1bdc3bb21350d1e3a183bb20a50b261b982271d923262146c051043216bc2474213a0ee2afa048c0911dd6084c6c7902684271d0c34c854f0d9a02444838ee10c6637941f981df051a0b247d783c10426028c6e08ec685930a341c380910e8604c4319854f0d9a3b846f283f303be404c076834705920f141c585ed0cee37441bd909101223bac55f437b8e8604c4048904515c10b2677083f30a9e1b3434c83a705964102146c0911dd6281a118c2671e4104c61f98699079237042084091851a1d0c1f9854f0d3203b41bd8da1159e077c1648231078a04c4483809084e303040a381c681230b241f9854f03be3b843669013012209c41a3437b8e860fcc2a7869906f6419c0ef8131051f0fcc3278fcf032904c61e2813102560a3c0e3437b851a1d0c0768ace868f0d1c1bd428d8e860eec83783770153404c1dd906f07e6153c0ef834520ce3b84366869906f60e9c054828f038e3f3c6fb4271a0261b342e8854f07e6419c77083bf041e4172048c38707e61a646e08271074e3c6c333828d012241f2007c00f0be519160da81de8c17182c32286ac9e3740ec7fe438b870e0e2c3474acf85920bea319c64f0e850dee098830884270dec109809104b10c263198308938b0d340ac81d48e872b8c3a1860d0e8627147c985fb141a42cc0f58f1b204e374c0578da9027a3f941e486971206241c50b8a43159e29b484e83ef21760c840ed83a704e63b1a567c267159e3f2a4e2c9c5216542d61c381bea1673c6c55f509d9b5204f485d8fde9e371d0c1de869521262ffc55283d9070a0ef45ff8aa5081e102c16b83e507c6285c5368f930532374c7d181c30bf6290c0578a8f04ce0ec417f8f1aa12741fc721507783d6285a3a1d0770e862afc0f8838713c116ae2d58650a10f051c85f508382ea424a3bbc7771e7541de3a18abf03e207ac1e989e1142e41dc6c790829b5b0ebc1aa8e511b5a386a841caa515c22afc1d7862d204e420c1f78fd7213a1fc437f8dab21221002841d027157e03b417d90871b56424283bc743157e07ac50b81f113c2363c7ef8907120618b45218f6b14da420c1ca83051b8640ea83ac16b058540b60c08e4780c606fa3a1c74307720bd4207840d0702391a3a1cae10d2a290c1dd90b3070218bc6e28bff20de2b5c536902d20ea2a9483b8a170a861d0c6d58a8e8e87070c13383b50c720bfc3b290b70e9a1c743a181d50576072c19a90b4a1670eec8598e4282e30f640b850a7877a0f848534647877a191a18ec3ab063942fe06181c8a17b0c1472950bb9fca40ea39cc1fb0e72087a848d091151d42e61d786a89c43175c710503d8a3a40f285bc26707621be2775c3bb1dd5394e1b98e52a16b04dc18e408d8bd60234115825e8bbb03a42ee507f9f2628341e4869707ca41bc6e98da9081a0dac19080a585de0bd405247218e3a1c8437c874505fa41fc15d50b387ca42c61c1840a8c1b0f1c306463f878e18fa841c22706e240421c7c38f05fa420c15d50af803e006407250ad8cd61b3a855c79b0cb90d061ab83409ea30ee417a8f50860f0c1c1a5431b85fe0c6a854c467013926461ec81710cb6058c4c84ea39d4609626e7c57f0b0a1872321c6390a5a04e46e741718a76190a0b6c171000e05b2847c653211d429e375909aa14b2b8c30b8a6ca147058c16150a1860a0d3284fc7250c46397284ecae31e762b6a7cac37306953bbe1cb82d28717096c1c5826085931b341648ee08c130f8c7ca46058f2a1abc30286091ddd426e1b58408a0eb41d453650998b9e163284bcedf058141de83b8a5307b229ba84ac21b018e0b3a849c3051ca542461aa8aa481530b2c054438b8086) (q (ReplayFast.packedGroup 6 0x2dd2233c24b083e093c34e869b03fa174c7c3858c88772e5c19b8bd8855f0e8c1cf823704960d2c123875d171a188c34e83a50d320abc16784670a1e3934159843b166d143e34e869916560ad421d8b7888cf087c5278b2b08ce02645b980fb12950abe11b875d0c460abc10f8b74855f08dc1238b8d0d3a1a6415482af16fa0acc5f7843b8ba6189a157c23716ea08dc123824b0eba2e3415982a907460e7c1a580650f920abc04d8099083e1a7434d869903fa039400b84e90876197c2c686270c5216cc5f642af849e08dc123824b0eba2e3415582af05660e8c1cf834b018e10d42f387b50f7a1f2434886970d323b6454e8a9f15d21a3434586d10c6a302429f8e9109d21fa43f6865f0fb21bf42b585650c5612a437c850f076a180c351475d8f66179c3934749836204ac77347478ba2189a39cc69d0d3607f420e85b50b191c9e1278bce8e170acc2f887388e0716f42df8b708cc72f442438bc88b5f2dd45c68e4d166516665de8bab089a2c122b4c5950b262ec22b3c5c91cfe189480144fd877a40fa152c061054913ee2c8829689bb31142258c4285cf03e4173448580b60ac41524483850630d2174c74905d1119600b902a88c31b5c7bf43c38b2a3fa2152c5bf1c5508760ef876681ef0f0c7a0409f8a920f940ef40058cf6027c002824319fd00160028447213619ec07b8d53208230aa07bc67b000a03fc04f80f7047e33fa07fc7471ac903de33d86772136001404f87472186087423280f708c230bc6088c07007a03fa07bc03318f6361c67f8d2701ee08e43818cdd1be23c2a10ecd5519da30646a28239047e11946668d1318da00c407b81d98e4e3c2a04fc67b0cee426c002809f0436111c6a98d871ae607643a38c2b1aca00cc8208eb308ca32f463d83351ff637f41248cdc83b3093c12a8cdd1a4e00f478587250c4608747598d650b92397473f82a918f6044c07384bd03b2157210ecf0b0e4a188c65e87a9066a01746b2821d08ca0ac463d409f888e12ac86190bf049e09541218eb319fe354c6c38cdd1a4e32f401e833500ba3c2c39286231c4608746c282b11db231ea002c67b000a027c1528cfe88c3093c11c8c0c854b090c23090c6813f19ec00282a5218e17b4223804508660954127809f213619dc6c38d6519ba349c18a85a1090a1c9439586230ec23a043d48333197a120c2728d95098641540cd8cf08907120c807448584123c1c1418c53091a3602241c67b0cee361c1278cdd21360c5412a84c90bda1734331848309fa32f40d285668907137420e8e590906121423d8d8118a60a842c690b310f50a9633d8677013e361c15284471d6632f484d85ed0b9a3ac46158cdd034e07f438484c90ace0c5c648843d083a198c27d85990b19159e19a835f0eba15a43118566854b426c33d84471d6632f419a85ed062a168475882a5086613242b4905b06bd15a63af875d0f8a188c2b4459988f63962152c02b009e43146fe409f8cf62f72002c41d088e17b42e6867b091200142328599013e0e7c1cc869b074a1a7459c90070b1a2fc40fe81ff090e0a945b68b8105aa2fac14382b910e5027e2238005013e001422385cd20111666244867b18a5027e04f85ed0cee1734219847f1cb2427204fc4fb1e9100162448447213617b433b867b013e01141278255090e10cc264800518b230dc61f8c55062a16841418f19041100162f68447013e011421984c9090e093c12a867b0cee426c00285991a06339c6608d01062a16848644599813e1224243824f04aa0a8484d867f0cf6349c1fc8101081e35946c08cdd0b920a1c01a87331286044c63d40ff862a3c2c395876119e1027e33d86770bda426c00284891b0e2fdc6238cff00ae314c016809f0e621cdc6f8835101fd027e623867b0912314c33b85ed21362fdc0028cff00ae166404f83330cd63a0475d821d0b860aa40748d668b3300b467f80571b0e111c3848cdd1e1602c639683510c79027e623867b0912314c01686770bda426c5fb800519fe121c23f80571b0e1734218859901fa01fc38187050e1637c43b08f0b19ba09246938cf10616086413c80f30162027c2d78e5d0f522f7465e8c7b0552396403581d901d516be02b8bc50b5e39643628dcd0ce603a427e82a9195e0cd410e4599899219ec33b8d872136166464840ff80fe3c2c07f8d1719b9166602b802d1b02166431ec0fd00fd16662cc8317005a1c0c6f887c51e1618f466e856b185a345e1248d2699e30fe41b14c478cf630aa399ce7f01e61c343994c2d850a1ef43014bf78cf62fdc84d40058912111c1218239047e33746c38cf1009e10cc24384c9000a2fde0d78c2a800b2fdc0188f0b0e521cb43868351000a01646938c5301fe01fa002c0311a2e311c07f8281000a01fa5fbc3150b4230445fb8c2d2193082c1408f198e521cac3df87c70c7a15ac3014cf1a18a30ac6b28d271922314c02c80ff1e3116be68b8cf1188e16bc6b350c7985635942288d72a18b30ac0d68c90a17f42fc6b24c9386260c546494ffb806633fc6938ffb1979430e6158d5308ae35ca860c0311bf91d1e615844d1aa50b8e03082b31c461d1c17150bf9aa611246b950bb817e125a859c287049e3372851c063013942766ca843c810300c40404e2f8b9238ba84dc67f0cf634f2848c315050608222b4c63d0ad2) (ReplayFast.packedGroup 6 0x17ac0fe85a902da09241078b97042a1a7434d87390b1a06845dd4211866e22ea0d0c1a1089a17bc47341a183422ecc5c38399073e19ec2f78409176a0abc46341a183422dba107c003172e08540fe8b05049216a42f5873902da1a7434d858d041e2c341578af507320e7c33d85ef0812231c587420f95e606861cf83a30ca60cdc1a588ba82db1a7434d841f2131000e0018294805f1654015c5bf0bc1000e0018ba908b2165401583510f723b145ba402b972e2dd402b81af0445000e5cb82150bbe09840b68295041e000c017812b16ea068410885910b2600ac5f44211805a114c76287cd0f72066c1a8872f1d7201ac599420f805e137c10741a1972e0a5410881af034108462c88593164a12345f441a1972e08542ef826102da0a545ba845300b21ce42db8ec50f661ee431183510442021415480ed03420a4c58e41a19d8a1edc3b080510616087a017c1ad034200bc59e41a188a601640d0420f88a6016421a87390b6e16d42ef82150d361a5c384865108ea0c2c1078327091212dc1088b75054606b60d68b3c8547020c3e8870505521d8410fcec105f50846016802f1621068638385e682db1ce42db85b5083a08542ef8261172e1a74292851f073e1a641d181fd02da2bcc57d8e210ba60d2c5868b09066e00ac5568b071b6a1ecc3118617043d05b60b682150bbe09840158bd082db2e5c5dd87390a3e16d40fe841d0d3a149471085910b6e2f645ba82971c65000e5cb82a30492085434e869b03fa000c329829508822ddc5a78057066e171c71981a70e6a1cdc38c835105d62eac0198083088e166420f87c30616068421f821102da163221fcfd304322f8c2b78f1d0f810686006804d167e10fc0d042eb84922ddc719873706a21cd438c81a7066e194c39c816d00a20c2c3e1416d84922ddc02b869905260bac17b8b1f005a3c8c03f844701de2cd42ee80e700de07446f584e902d91106151800316ea00ac2dd829500ae38cc39b862306a21ecc6da8b51034e1f0c185844104462eb2220c02b00a20a4c590802d0c7900ae34e8697005510e634e869920190a9e5dd8ba917a6174c39c4295842a2c0a015c2950c99000e1518249042a000c5818b750056175c5ec422388b23c42015c41f0d3a1a6c0fe87390b1a163c0158bcf00ae088c5a6402b979e11645d44003854609241d1839f069208540158739055e2ff421c8003160a2bcc1538af8800710e4001844088731a6c34c8b4f16aa2d2c5a487030ce613a421c8e790785000e19a81a700061ea47498bbc80071a6c34c87350e6e1c641a88003010613a40198673176511065bb8b4516e22dbc0d385951e3d00ae5ba85b7042a2ff41518249005617445f28b0d16aa2f0c2298e93034e1cdc31183510f663c8c0418edb164e00bc5f982931fc62d0a015c21517fa0a8c1d1839f069200ac19a8b4c805716dc75d86230f661cd43b0856f0492085434e86971776133c22082a905d6183c01584fb160a36d4583402b8b6e08540158b051cf62c1a015c56f0b6e069c3e8802b06bd11062db8ebb0c461ecc1248215088113ee10a81a708a60d7c2cc830b00a100ae185802b0431133e5778b4f16a6114c7014441888229542238699155a185c2f38be088832a6c21dcbcf08a62c0a151c21504c217ac0fe83a3073e0d2410a82610b520a8c34e869b0e72163420f82af0bde147c291841f0a160e8c1cf83490d3222a447088eb0cb62e6c5be833516a90abe5818bbb089a2ea2151c69d0d36147c34c85cd0ce63f9c2c64215846e091c1258215088e1c9c15182af088210ea233cba908aa2f2221dc3a3073e0d241d2869b0a3e1a6429187030a060aac33985d105a22e5c21d8b8916e22d2c5e083351fed10ee2278b750cc613ec03087a9168e388c5a942af8e4e08541258237055e0a8c10a84470a3e148c2828eac854710ec10a844705463acc20f87270496091c11b824f0d3a1a6c0fe868b0b6616342db85d316ea2e345cb8bd917a62ea419b82b30b2a0a5c10f443b87460e7c11b824b042a111c1518eb30696091c1d287390ba60b445ba8b8d172e2f645e983371fed0a8e12382370496085439382a3055d0c46188844f08aa2e7a188cbb708962e92157c70305562eec2278b75172e2f64331806109f6021a151c2ab0e720a8c5c642ab9776112c5d442a38ba22eec1d2839f05a20e64225844f16ea2e5c5e48bd317520acc24384890cc6101c1518b1d07f20a145104215849e2f3c3ae86230496091c34e8699171a085428785bf169a01747818e6b0442388c5cc8b9b05521d1a10ac2370bce1ed43bd82ab0b6e16fc10a87028557091c125875d171a179c3db87610c461a6c34c82af0a1e3aec19984670556175c27f8672855738643118e231d760ccc267822105560aa472685250d360e6428f839f0d32148c2b2900f0ce617445e08ae91be62d047178539080e0fe40d5843b06c6026c18887431565159634e869909d210e42b244cf8d361a645cc85d10ce613a427f84391729119e199824b172e1d743118e231c320e640438bef08ce2f0c71784e9201e072a21dce191c5e13a43bc80991381085611b841f00861a7434d852303fa1ce42c68b6f0b6608545bd84cf0e922cea157c2af088a10ec28745658e8e2f02287c23716e90abe11b82af16ea10ee0308bba855f08dc12582af0876)))) (q (q (ReplayFast.packedGroup 6 0x21c65682a90572358c0d88d5f190e187c77b86c307fa3592041c41f083a350c019824b049e091c6988d5b1a2a11546ab8083083e10746a18033049e356c22a8d57048e34541258d311776111c1fc88d5084e103a214cd65084f13ec25e40838226020c637431781fa047468e844b1a21094e68c84491a2108e620f841d1c0908ae20f841d0422112c26e82851a95084666982831ae903fe1408c4c81fb03f46a3844b1ad103f622784491a9100ce20e841f04563ad421484cd01fe1a0433d80330d6a03f411f82110dca4002108c22b083e1074688844d1a2903f6115841f083a08446b18d6119de18a471983370b8e03f2108c44d1aa2353c67585c50c5238cc19b80fda1561cd2019c41d083e08ac75a80ff0cf61a0421484cd01fa084418b8033089a358c6b0859f0c52109c677823904a6333a213c41f1ac218a471983370f621cc439a8c870f8a1d84199830b0c760d7434f83f70de10cce0138015083a108c7734317883a107c1158eb50cf61a042668027003a00542118d431aa2353c18b8ccb047233ac3e087b109d213b46428cab032a06441f58e011dcd0c5e20e841f04563ad433d8d510d02353c31484cd01fa00c4129cf0b062a1594395869f0ec21bc41fb81af06c5084620e841f04563ad407f868109c2066c20e841f04563ad407f867b0d021b4421484cd084e03f422086f10d3e0ccc129844d1ac635843148565199e08e41088cee84a7107420f822b1d6a142c2558d431aa2353c3148565199608e41298ceb062e0cdc3e088ad0a6213ac2948e091d7e134a2b2c0311e16168418a872b0f8e18ea199c19b083a107c1158eb501fe19ec3408429099a0ccc2b28d4f0ad243046654569883a066c2ba80150472094c1858db904311596199819b083a107c1158eb501fe19ec3408429099a00cc2268d631ac237f466782490472345467787d31c651106223850b01fa3e5c25e42539aa21f0c67540ff888e142c07e80ff1e6212f207fc41f083a03fc2148253099910a6213841d083e08ac75a8687070603fc21488d50dae245a214c41f083a08ac75a868701fe0dcc1c386850cfe109c013801d0882404c0ca8a0d0852159445d815f02c621822b2c22b083e1074656844d1955109e2ba857d01fa160c21344cd8456107c20e8d31089a34ba265c59b007a0a0c300824c88530e1c1c188450db220da115c0fd083e10742658ec91836308434080ff099a08ac21489110db223541f38fcf0ad108ae2c1857d0aea161c11544cd8a16107420f8ec91842132c3408d9a8997107c83788ff09c215f420f850b0956309c60d8aff1602159407e85830846166461485010a5e152c30e8c25120e23d426584cd122e1adc24f8eed1c11166607e841d083e3b2461085750afa160c2c3867b000a19a481b89170dae1b4c46a8911077a1aba2b2c41d182d11062a5844084a70ff446a40fd883a107c157850b09f603fc2b28eb50b3203f479888d507fa0ffc69882531a2903f62cc85a9083e122c07e8c448b53107c00e8421083a108c29384950a9238e463780f5103503f607e881a8b33108421185270a8a15a621b88fe8acb107c60d841d055e142c27d84371e6e23fa287c50f086e2042287c5451b65142e20f841d0a16305c60d84491839142e20f841d0a16114422b8d428a17107c20e8d47089a355a27fc3ef03c113ee21084230aae149a21ac41d0869137e3128f0a899f0fbc0ef4441883e108c7fa443f883e10742f7809b08e510d65d48db28853160c2be8575084f161c81b44098d32151c6d942e79a4a13b465040ef989233441408d1881070fe4173407f81de01fa02ac05501050f0e1e18c43021a0464635849b1a8d0f0e1238d11049634bc11b8ceb01da0f0c2278d4702263bf463543c3815e08dc6758061048e092c69780990786351c24c8d4d0faa35442048e37092d10266978d1107f2351c6a9840f0ac2154c55743c38b7a03b408c811d0226310c6888c6b014208dc04c8ceb0ece07443e5432780b200c471640838062069c0414323836a4152175c3bb20350a9e65681d318dd0a8e2a384bc852b1b1430e4293807a10a2126c2831c2909162ad86f0843f16fc083821e841f1a742e5820e846b1a741d2839f0d32187407485d5059d08ce24f87968457244448b86d3206d08a630b8ad0842b2eec5818451179106862298bba810b38a457e8453176d00ae02d8e848007000c01584471bce02145dd402b842a0a540d0802b0bcd085610a8295000608d4119823917262eac5c385e70f720d440818e8c842b021400181fd0b6a2eec34e869b083e176a107c6990c39021610a8085160506b624c8b090baa1a7434c849b0c4e0b345754085810a06860018239179d021622985e7041e000c0d087390bb208ac1148233171a114c2de87b31c323fb427487b906a2091408180850336065409581ac848b2d3402f8bd8841f000c11a8b96805700cc01541a188a62ea401983c300571ed43bd842680072dd414a81a1041e188c3d9800308a6179c0d04003841e188c3d987310ef606840018245005610945e482a708b6380a122c245005709342b4802a849b1a6c34b83230b6619442648ba90b2a1164744424580561644111c48717a1083e0018245041e2e3210fc5e31d6e3fe2107c1a100ae388c5e98e750552393a0d0c003049a2f3a001c003179e) (q (ReplayFast.packedGroup 6 0x39fc0308e2301e600cc01182570486093c0138447003a005420e83fb0f5208dc04e82a316be31741658cd68547066c15183630ebe37c415385a11e16082401e82831a950a9e6a782a11af90a8e1898315191e06c465c4237a0962352108c0f30066008c12b8243049e095401380831a0a33146718d271a3e018410887250c46021c692840f07fa19dc69186a1062a2364793889284231074019802304aa34441278cc5007a009c68f859b04ae341407984470aea007400a85871e0a082c785820d190230f4691830b023202747c9814b0ca103ce019802304ae090c127825501061074340867b01e634446828cc519c6348c692803d00c208aa079c0230cf61a0401982570486093c12a80270106107407985c900c208dc12687311be208446658d2f1a9e167484842118066008c12a824304ae19ec0418027049e1a0407985c90422018412687311be2107411b84130b360a845af8c5d1992336466d81130c520cdc165870b19ad0a861419002849b160c2be8e2304420aa412680870c42123a126c5830afa18846c142379a9633546bf8d371afa00f4115c4df010d084604180270066008c12a824f0486095c34080f30b92107473f87311be208448418d4a8423020c013803300460954127824304ae1a0407985c91cfe1cc46f8841d094208442ce8283041206448348d2e8423020c013803300460954127824304ae15f4340867b01e6172473f87350f36160c6648cd919b60cdc66b86290cba1ad430e41918506159a079cce9197e33dc67d8283062a21f41d0889e81cb046404e40238046107401380830066111c079844b18d6039408c811d062e0f0c11582a110f903962c1857d083a039430e84a11a9903ce011808318e603cc2508d7681e7009c6ba802318e610746a480830066111c2c1857d0c3a188415480e501da046462580f3062e00dc1428cf50b921cca079c241047a08dc69a8d1d19a6084480187290e960fe417040e5881212f2011c01d0066044c01180e501060054223801d0066044c04e8023086e038c47f80f187de3f5a013c48b054e00cc223801d08421074211802305d2149c0788027054641c46bb8c4f04aa093c1218d2119ae03cc63b80e30a9212f2013c0f10842108c01982a705d2149c04185830afa009c00e8095022609346bb82950c3a35e42a7854b032232cc79684ed10c10936019811d0226025407680f10842108c15382e90a4e020c2c1857d004e007420e824f0486095c126839b0666313c61c8c411dd20a5430e82c918a2152c0ca833705da22ba1cdc5830afa009c00e8d0519c6348477482950c3a0b24692854b032a0cdc17388ae866702842c1857d004e007420e80f3197e335c2e487cb0c3a07440e9854b03223252079c035050203cc387872d1c2a400c2b1873319d509366358c6118ee30c462e8c5f1dd23ca4154909e81e30a9c0418033083a03c4089811d049a093c12184a118d631846188c5d18be3ca40308fee849b093404140f18842108c01982a705d203c429342ed98a213b461940f1888e03c425e42e98b0615d434b8399074a000c5e7860f04aa0a72078c08300660074011851f0a92038c17480f104aa0932078c083187a3184078850e85d3008c00e854901c6147c04182e9186203e428742e98a3e020c080850e854f020c0198447083e10742ef844b09ba10d41538317083a007401184bd0a92038c63580f110350a9e041844b086a00cc22385830afa009c00e841d054e353430e82a30a9e152c04a8191195621ac47f816110850a9e20e82e902260a9a174c10110350a9e2508c6a849b128463940838066107c20e8d43010633bc120823d046e090c6988d15199e356c22a8d57054e00cc20f808319de08f468a8237199e090c6ad841d1a8611546ab824d0e521efc2d1844705d23574141841f1776160c2be8421084605bc2938d5f05461872174c41f0066020c677823d1a2a090c6ad841d1a8611546ab881b09160404622424d883e10746a185a3007a3c4c12682ed18890a9e0768119188a0fe414082e91e25020e20f841d1a86020c01982a71aae11546ad825504ae109c04a841f1a6234541fc8843035623546438f310d020ccc1cd8d90884f107c019841d1a860a9c6ab84551ab6095c69882551a2a15d42be84470106333c2c1801d002a161c04e819b088235941fd881b11aa12cc7209036854f107c20e8d430106333c2d1821b177600cc223801d002a0a9c08982cb013a206c6af85c3084e34c42668d1504aa356c214819b07fa178477b87b3190e188c0d88e931959133620f8d310336357c667821b05ae0acc12d888b088235941fd88d50c120f8c6dd4427883e2eec2c1857d0aea161c12883811a2a23541ff81f71aca13ec81b42a7883e10746a18083199e00f40198c6f054e34c412882571a2a356c72687311be23c4c3d38c4505060bb62458d5c854f107c6378083199e00cc223801d002a0bb468a811d04aa02746ad82a70362321c70887250c46109a153c41f195a0a9c19a886b1fbe22ea176c41f18de020c66780330562222c17680f910350bb61a9841f023231141fc828111aa0bb443e42cb8b16160c2be8575004e007400a858700460394071861d0596186a220c41f083a350c01e86810cf635846b183371bf9109e02d819b0b7e107c0418ccf0066160c2be8e930442) (ReplayFast.packedGroup 6 0xac04283fb05ae08d41d2851f073e06b4033806900ca018c15281e3059e022c16382b1059a0c44141849b177d0b3649e80cb13d50b1e1638b34835b00ac0d68084858f2cc42278b2e854b2ddc5b8844f16e506b60228387013a0e6432541078cfa1412070c51f073e0434070408585ae00ac11a846d00060b8416382a5010a33445b0848f15e1021616b8003020e021412e85e70f6a37c43d3803115fa06b457d410797962f7c5828bbd020e16742288326858f0b5c11a869d0d2e0a4c16b800306220dec08382cd16c62f7c1638bbe859b0b5c001828316ba126421f849b1652097434e86990baa0b34313437b80062bc41418b0685c311b4170431187862f32170c00305ae379c12e428180060a042238b6285030a0c1408b20854b0b5c11a869d0d2e0a4e2d6860e846b000c1d28399053a12341bd402b88da2f3c0158bc8836f1324215402b85ae14940158455036e0a4c4718491054a08d400a803f0746148c08680a312360272152c06304690a4e5e983fb0b72115476e41f9807a37c4106877b052607e420a86970d3210d431b8ad30c261bca10fc5250a3e148c35d41b7960611b40158109020e06dc22a80030d3a147c34c89750ece0e6c836822916c906de083846d0212115416b869d0d320b1c4ba81b720da0b3409241b78d32379c5e0849d04522cbc06d876682130b5c001825c8057000c5ad859700560a0458c810916de06dc57c845b0062087a0dbcb6f00062d6c2cb8399007e119c2428b2d00c6043404e81b703950426084824115f104260018b5b020e0b1c230402b80062d6c2cb802b15f2116c0838031043e0b1c2308b6e80570e9416b83990006042414e851f073e00fc1528baf04822dbc24c8b9f00d200ac04e81b508ce0872015c0ed021a00ac59642a59c9e090415240e1813a191407042a596de000c5ad859705ae0e941cf82a9059e3b645cf83110549042616b869d074a0e7c34c848f15f228f4188810905c2174c76c861f04820b3a170cde7175e000c5ad82d7074a0e7c5b782d1056600ac49e82e1165a043458c448f88b628f2236c68717b911866f38b9e888f0a14589444194d2185c56f42298452298221fc00316ca0a0c5f34435807a1dec6f882930c720832214c11920c1109e7188de885cb010403281b101390b8614082e480c3005405d8e72802b005448382e100c207dc40d42338a761a5425f85290aaa1e843f2878d0d7a1ae4277838d0465108e3f28e90884315341cd406180c2235220fc51f0abd1076177833280c301847cb8015083a241a030c43f00c1107640d81f31085104e1dd85f488130f7430b80cd094d0fee0018b5e8787000c668828317150dee1d2837a877314b425f81391f050e6e06d84fe8427084c7d9437b80060a7a1b1c6eb1e950cce1dd8406865b036c770431786b608da176c3e705d90b8605f8dd305c10bb63728f9a85d30fcc7e742e78c920b8e3758a0c81cb3b8407286cc85c3160c2ba8421083a02fc24a8f2b0c1d0b2e2fd8494854f02fc0e742a38792073a108c3b704210a861f98fd684a71b44048424d87e640aa11cc3af1ed908de1d98db71ca108461808365065906461f28fa081fb0fb47f840f38a6a1182072c0db0c41021e6e38554810740743b34015802a239c2f7801511ce021c041841f083a11cc46a881b03e2026c4214087883e107403084bb08d9020e3778561096a018600a88e680670b9c68a40278a8a140a011c3e51e2d00760668c62802b020c20e8033002a03f4121801d19d6018412b8023049e08e412a8027010e2354079867701ca3542079c41d1a9e414c18a889e81cb235419b88bb07c20dea043c41d0d0219ec6a78d51062a021c19b8e0d06b9009e20e80330106005407e8257004609541fc8252803b10740418015006603f412b8023049e08e412a82530486107c224803d19e6018400e8d6b004e0fec85f80050d0235c41158d6e804f090c67982550b9201842c1857d11aa009c80182e310fa1c946b68f510c463ffc30f40278b0615d413c860f0dd60ef485386af117619dc19b8d70803b020c00a8033083a03f4121844919e6018412b8023049e08e412a825305060a843928623010e35c41fc85fb0cf60072011cd2f089234ca00ac083006610740138023049e090c12b8211002a34bc5cb8ce91a6e3324150819100c21c9463386230226388c1658d38802b084407980330046095c1278255002a33741fd824c802b020c1518061042203cc01980230486009c20e80151aa636045ee82a103221c9463d86230226388c1658d84802b084407980330046095c1278255004e0fec00a8283003b23541dc887c802b08441fd80830546018411b80330046009c223801d002a10746a586771afe021c19b87310e6a37c43b08f2906c231340cd80e48547084407980330046090c67f83fb04ae0954126c40f11a908de10880f30066008c12b8243049e009c20e823719d633a465f8cf719f63d0c2cd831505461cac26587c70ad618ea11bc21101e600cc011825704860954013808300c217241538731046e0932153c257049e10746f882a305c23372151c2a70546168414182a104120c5469742e199aa332482283fb12221ab446a42a39a9641f469b4237810617241088e7f00c2388c019802304ae090c0028237172e319c69c8113059508de04185c90422))) (q (ReplayFast.packedGroup 6 0x1b547b580c5146109762118770848b280c0f389bc84771bbc0f38a96846b151c074422f86720cd4672422999460cdc64b42238122204a049c093011e00a210fc0a3008e005210ec1e10726073210ac3b705e501661e3863f0c161e543038058841f19ac80b407f80de37aa029c053005a01fa104c4bf0a6213c200ac0151b2d07e600a82ea83a7005477f41b3802a14520d6c015068d068600a9084831700547634155802a18120a6c015045d046600a8618822f00548194113802a0552088c0152075042600a901a820700547b340e1802a062a058c0150299022e00a8dde810b005471a4081802a1ac202cc0150b1900a600a802880af152c33486c6807312fc01ac52d1f0500ae21187d68003021402b802b0072000400185250a3e148c5af8b970b2e02045dd8e610f6a37c47088b3d1d5e2f5c02c8f0b041200c401a8b030d7608f42468b8d05062f42042c057005600e45d48de700062d7c2cb8bbb1cc21ed43bd8f0c8103379c0154057800200e401580570c6a000c2c98b5f00b2379c5dd85bd1de62eec22785df0876000c5af82090206020202bcb9717ae015c6f382aa810308f45c64057802a000c5af859703fe1a7434d85b11d5e163459e85b71de900ae01c85df0002000c12f80390bbe0004001825b007200045ee805707f6020400183a307321a6434b851f00560ca45cb8b75167a384418987250e56188c3b08085066e19d45ec408596ea16fc5cb839f07463a0475d8bbb00b63acc599834b02220d7c1ae81f112a902061fd80030d3a149428f839f0d2e0e8c2918349172e2dd45a683351d261cc43bd8df11c222cf47578ba9007a400c13c8f6517a2082c70986bb022e077c3b38a030556074c0348e391665015e02b83fa80bf0a5c749402b808206c40154057807200045ee80570bbe147c34b86990a462e5c5ba80590b7e1a2c7598bbb1df62ea4022802b0362139459e8f711c222f446f887b51b69015e000803900ae01a42ef8ec30d15015e0008b9700b22dd45dd8b4d034a383a01ccbcf00ae095401c405980be2e5a01ccbcf17ba015c0008059047e00e43408b0a80732bcc0018af115ee1a7434d8399073e0e8c31a8315065600e433d8b0c8073005432983370696223c01c405980062d7c5e7805717ba000411f8059010219ec5ec867b17ae0e8c1cf834b00060e641958b9716ea0c5419b8a7881032f3c3408bdc80b32f3c5ee800101020abc10a84890d0200c4292851f0a462e5c5eb8bbb0d763c2c02c81af016102065e785ed0d36173c34e842680af2f3c02b869b00021a7400a898f0071015e5e7800117ba000c1cc83a300ae1a04195405797ba00045e780570cf601940408085171a0fe45cb4085873e0e642038699150e147c1d185231bde14045408bd90cb629dc1218f9480af1a5c5ee800101020e7c1cc84070a3e1a641d1852303be19ec1a685050de2156c02b8085150e29dc540865b17b102165c680030d3a0e941cc86970972083c04285a509160a74307408580060e942928399073e0a7c24a8fc705a6252416f8a1e80af122411a848700ae28aa040c68100062e5c5af805f862a2f5a02bc00305022d6458b8287171d00e62f58eaa8057019404e811d05f20912000c08500ae00e416b800308da000403b825c8003015c01c802b08da2f7402f80030d0619f41498109022600045938b7d01162da2000c43905260b5c1d2839f05a2000c2dd85e10f6a00046f8808116ad00062dd83a505ae0e64001829d00d20a4c21c87b50f6637c43118e4d1cd6046414080e103423c4c70a8b230002388a0d0c1fb00062d945b382b30be218a443a87ac82330e9416b839900060a7434e8697043e183c783856f06622ca2089c069070e10a2070c00316a22d8c0da8f1308522c8202fc03900ae00ac5ee805f0d060a4c58182ab0e06000c0708b5d0bc21ed46f88f1309122c6a070c2ab008a1c0c16b80030a4a147c2918b5f16ea17843da87b31be2188c7898e5d0b5e1aec154806301c1040e0018b5f0506198c155405f8072015c015846d17ba1a0c33e829317b20424291851f0a02000c0d687b50f6637c4311805f16ba2dc47898e4d1cd62c6c5978b4b023200fc03181b50139017e70c862305ae017c5ba85af169a044c0da877881033c4c58a405784822c0c6f381a117ba19f428f839f043a01c41a18057073e147c10e8523070e14044e68df703522cf202bc39f0a3e08741a18e8b1bca1d9c01c810306a61a641be838717a6015c06d822880af25644bb8963205e249201ccb8d17ba00ac1fd82a5080a1a0c33e823b0072015c1288b0280af16fc001839900ae114c22c8bd917762ea421c8bd301023c3c1108e6b16660aa45a6811500d60bec243826e8103188c3d98db5044500e600a85bf0a3e0e7c34c85e50f6a1ecc3dc8df10c460d440408e8b043a1d9c0358251161600e4576812b03661cbc57d843906622c242bf81f904522be4027903a8103015c0188e7501021e9c15480ed1bf108ee11d8b74854b1a0c149408588da2f3a015cbdd005602145c642938006165c2c98b66835b3b142f285bb16f9021628f86970d321014122402b8d3a1a5c16b802b046a0a4c042408b9e2616fc7794085805602140d6808b008a147c1cf8645013a0784292810d0925022e0458766835b022c042851f073e019410e408b88da) (q (ReplayFast.packedGroup 6 0xf2c0ff81fd1096213c4378853109a0ed429a86d305fe099c19d87d70d52185c35f87e9216e2dac1418b9086771f943b286bf17220acc5bf432785aa0f94433887b11360b541f3891305aa0f8445b81c305aa1b441f1888705fe1a4c1e590b70fd23a42175c07704fd0b8e31a82e285ab0e0c16a8399080d0a961bb8fea852b0f941de8dc084ff16142bf85770b1240da12ac255182606ac5fd4255835e06a4641407783a201dc79c854904aa097641f881703ca219a12acf2f03a3074412a88d103ce226c1ad83ab1f22205c1d188670216244c79a888705b2097212ac077107d074603b883f03e22342075c8d10682243203bcd8f05d60e1c07583290b0a15dc30780771fd6038c14a8f4d0216074445b86930652042c2c285770c1e065c12a8355113509561e681ff03fa426c6838cc319c210045c18d0d0ee20cec3b2827f10f507460cb81fd114221fc45e83cd06aa0bfc6838cc308022e0c5c2827f1c3d042e2a486d10ab9038e16f887a80ef0bac0e8838701d603b419481ff03fa0b5c17d80e30da21b8c12a825f052a01dc0cb85491e9a0fbc0628fd703be031c8078e3b039212ac057810b0e2a1dd419383d30802226c1aa82a484ab03ac07681d105f6038c36885850aee0ca430782eb070e004c100820304aa17bc0df81c10002056414a83ef018a05f471d83a7018e12ac0e2814b0866125423c835e864f229419388c1079a10021afc8e311f623c421b8fda852b07ac43340e3870e03ac07681ff0402006c0128021052a09540df8f91203a3cdc0cc8dcf01c50a561c380eb01da16142bf81ff0402006c2c480210d1a407479b855d1f220a54071867285d723440e8c387065215dc2c486ef1ce2074412a868f0c5e19420e8c3870dde006c01281bf203a157479b851f05d60662075c817070e03ac1bd82f911a103ae194890d01d6205c0e888671e9a3cd480e86e3113622dc4438913074a0d541d7825d84ba386a0e8c5850afe1b441a080e510cd03ae1af88171f220d4c0e883290aee006c2c480211136244c04a837b05e2373c0e0888701d6052c30b80cf0ca223c431c8c7c86bf0d7c1e88817074a226c11b901511e10e9616b837e87473cac43d437f870e0dee04a898e86c30d5445b435f8da23ec41a0435d83fe004c00d81fd1d463faa1a4c6e305d10d1e32d82e086831b5448943298dd20f247c9856109160732193c8db06aa23020c1c1831d390c8625a856086231a5c1e48dc085eb026c82b42eb87c20b561dd8dc081c7038c1f482d485c30bfc1a042d3895a25d214bc4b112550936349852d0ed103161f78e548103020454b80c5154a09340fb8966849b0a5c0628aa5049a020454b88b705c226f47d78dd31f9a29ec5558aa11ca21f5c3f281ef14060b4c52a8e91155a153c1f98ee103be034c843818a85a7020454b80c5154a07bc50182d3052e093417089bd1f5e29ec7e68aa11ba62aac72887e10ede1f5c3c687e50a5614cc06d832d084205645568aa30d7e082424c855485c30314552808103ea2a5a169c3d3079e2ab41968a54852f09340628aa501022a5c36c8296854b0314552808103ee2a5a126c0c5154a020454b81f7017e259a122c6171a35021e0438e9081b70fbc06d81da82d3153c12640c581022a5c062816912ce07c44de40c581022a5c0b48967018a07ac50140c59f222ab40b4896701022a5c2a4855d0dd22aac122839307de07340628a54848b15242ae86d11f222ab40b48967116e39540ef906702e6040c5188f6b14aa421c088423b85b2386a0b4c169137a020454b824504760a92167c4b91c7509162ae8549048905a60b486d1057712e42b0416982d24054550416982d23e4455642b18a8a1ba42ae416982d23874555416982d20a967bb8549140505a66d58a7b1ca2029455184bf0fba1e243eb86390a5a1a540e185410f2e11e425c8acd017e04dc248842509b102962a28f7681030b3c1708aa50dde0ac45018081137a07940f482d312cd02061c28080805700ac72840818776102c1f38aad07c62954207808105f20bd44b38f6b1461020615282eb154a03dc36882a5141a0eec0e583211bae3e4c34b8081014a1032040c6d11c7a0f8c52a86d1054a3e4c6eb8a7b015e17ec16b829914620ec4133828b0e761c6c3a08a55054a1b441758aa5053228c413382d70562280c45b8081155a150c1ef869f07ee3cdc36d8aa30fe6188c188896701923ff416082bb02d2185475d431185a60bae36882e11e62259a170c2b103da280a152caab0da20ac45018f9712ce0a947cd81e513790a964b386d10562280c1fb88b9116a0f2c1f383e3155a295436980c9154a3cdc5518d8f14620b6c13382a50bfe17f407480e70c2e2b2c63186550cb2100c0f2856d18d21d8c1b042d39e5e2a92158c2b1059f3e5c4b342cd81a6005214fc3bb039a0a7c0e542b1877622dc16682b1154a027c0e6821f03950b363f382b115490b1e0f0906702110ac61dd81f3137a362c80f8aa1154614a429882c705621e8c2588554858f0f947af42b18fb20eec6c58aa107ca0e1420586eb155639446d58a7a855f0e0c20e42ab803e00640d942a585b6099c45b8dd70776072c057829f140607944de862f1b562a8453d86390a5a1aaa14fc09f043e1f9a14bcdd315550a4e1bf81bc8503151c37383e70d9509be2a4879c818b) (ReplayFast.packedGroup 6 0x227428d82950a5a3dba14ac8f3052a139434181c0852b052c4794283882e106425280cb103109fe70e88088403105427e86350402097609b8ed6845f134428c42238836105c0b084f0843f191c40642038a9a3d6a100c4d70a1a136a0ffc0cd019627e2097c47f025e37fa0fec41908361da20fcc3e91f8902b60308ee5015907662a4811303bd074e2fd86d11f2507466af84ed196d06b617f8f888027004c0d641b380260dda0aac01302a9068600981d8831f004c14a418b8026087a049c01301250166009805882db004c163414f80260a7a030c01300c100560098014829b004c0fc4119802605b208bc01303a5044e00981a08223004c0c5410980260532081c013023103de009811681d7004c08940e580260442071c0130211038600980e08163004c058408b8026022a02ec013020500a60098028804b0174741401b8cd24092009c0250036004c2a880e280ef0f746cc402581ca2342009c01b004a03ac0098077050636ac167835c81d7039446580e381ca004c6c781ff01c5009607b825d004a12e40758e6d004b03dc072802481ef0394009837f1b5601dc11140eb8026363c00d80e501d6038c4684025804a0e22072c0131b1e063a012c38f10c60e2432081e7107900861e0864a8027080417c801300373874100401391a203dc10082d70b0a15fc17b82f110f618844438267079e080c00980251226074430b87ed0e8a0b04063801b1cae192a00dc1fd0de202fc66f828718ad004e10082f10b0a15fc310857705ee183c07b8025110e234448683af0026006c010891303a2185c3f48d890fb21bc40a786a5050618d40d94025840639f42c2857f04020bc4310902500360094159866901ca0652101c5770b0a23442bf858910ce079c0f7883f040640da072c2010b0a15fc072832d0c42409433d8095074503de13f820105f208bc07b80ea84ff09fc10082f90da23ec40ff422f8b0a15fc2bb8589045e40da0ffc5850afe15dc2c481ff206d0e8e1c38c98871f1904410438990ae190446541ff83fe2342114c52b1eaa3942100c817040223440fb81f11206080c41f4201902e08a448682011206080c1c4420183e607b441f88670402407c317891311f623c436984bf1dae36ac09b803511350e261c4825c84030eec10043898dde064403b437b8fba1f8c3a886ff1f0906b60d68377811636520aac6eb077a05520ecc0df01ba00a40d090bc80ab076402a40058d120014347436187921aca1afc011001a06520a6c36902990abe1f182ae83230edc0c8416f8b2205ba1a0c357205d0ace33582b283070dd40c142ab80220aaa19dc5431ff9083e371820e8267419c099432787120e3a15ec6950579044e6d58112829b0fa40a643198a761d0a0e9c3c103a50c4629c904885d70f7456542d58a9e2b3a166c3e70dca3f3a14ac7bb059a3b82101cdab00ed080610082030d320f9c1d3428386fa01da13fc28311a20ef413f42838b0a15fc2bb8589050603dc81b428387ee1b44117822901ca07bc43340e58b0a15fc072427f8c9608a640b80f704520c4413f829507e60a0a14ac0ed01ee08a4111427f84fe0c4411480f701da088c16a81f707de0fac1f98fa3112e2214458890b07560b741aa8e1b0ee21f9414a42a586aa0bfc18e427f91a208a607b822904fe07b443342959d222212141c6d1012208be14188d081ef03dc03b42298d2e0a52111c22310ae1fe40fb88628447088c0f781ed100d088e46581eb102507fe36c890c83a33a4444341b189723d620a7c1d10de1038e0c785770026006c0fe8021054a066c1c3837b1fd617bc07181b10616053c21981b303fe07f4340867719ce331c6878d2d1a260cdc2d1803d1e1106c60c782a5070e0dec7f580e30bde07fc10181d1045206c43408ce71a1e088c69681f703de0cdc17587f8845319ec002822303ee202a0d8c18f03a20a941c3837b01c6263c0ff822f03620d3c114880303ee22c2117c18f03a20a941c3837b1fd6038c2f78da9045e1bc4159831906c2225c0fb87fe863307f46858c7f19860c6444d422f845e1a22175d01110050a96009801b00420a941be8feb03661a0469383f91a790b5616a81f103ea204a171c2ff0c850b563fa81f710790ace0ff820307da3e52152c18f03a2240c0fa883e85071b5c48940e391a2038c40b422f831e07f484d8005112a23146498dbf198d063e10181fd05aa0e4c0c783790656368c1524229850608bc1148c9e845f0cf41178ce0850734341178ca2831f0b541f088b705660a0c0c782d507c60f9c1e58913110e01dc0e1887b11360bfc1d986930b0a15fc2bb858904ce1db43f190370a561b4c74d42b385aa0f94433428385aa0f941418866855b185c0678fa8850701dc141883f0b0a15fc2bb858903d240da141cf570dd624320c7c2e3121a0bac16a83e7064e0cec0c78f5703d2211a0c7c33b064e0bac16a818f1eae0f8c0f48826831f0bac369833b0a6e0c9c29582d507c20f941e5801b004a0d0435e8fb311363d5c0c7828303d220ba141c3b303fe0bfc1418ce7067a3292141c1c30d2607fc0fe82b3055a330464e876d02be1f8c41282830d510d0619d832705d60d047ab81e910550d060f6869305aa0f841a08f9710050d063f481c305aa0f2c17f90b71eae07a4412433b864e0bac295869305aa0f8c1f083e707ca))))) (q (q (q (ReplayFast.packedGroup 6 0x375c09b80b909a6044425887851daa1e0406384a48797094c48781c30a6236ac0f6880d045e20021e3c8c9045e2242129c201102a242429c825310ca070c1e388ef045e36ac44c43c7840218bc0f588cc84a7080440a82531b56421c44c83b511de052c6c583c39f9a0e5405c8f1b022200a41c9903503b50efe1f780e503b50ed629683c284a70804129422f8d26105420d84190a5a18e4117438f8da23e4c20a862f1b52374c6cd8137091a0e3c1df855317450e3e2a98ba0843f041410f862f071e14c41da8695078e3d7443443c79b5204dc0e183bf91e60e8e20a841b083214a41d143b58c5e36a409b838f0a62105420d841711e614a426987850f1a13c47ae886903da05ac40f880506da1b821c7c201102a0dae3758090843f080448288d303ee2062082c105108102b60fe83eb03b607840c2851d00c202b416041fd81ae385a0a6c5310836105c1df81fd0df60e347d241058506087c082816102c605340fa81591192216445383eb03b607cc111880886bb1b6436b8918829b3e5c0ac8161029a3b54434414d86ba05340f9880c86bb01bc03181a3082e306a14fc8f70da623e213fc81d0da6207a10fc283020a07a410f86d104fe21a483f86d103d221a41ae89150da623dc2018665053e228a1aec6d1068d09fe10f828303d2105c20d853109e21e4c37e86d103e607d442c827f11ae1b4c46e9019071d087e082828303d2105c20d853109e21bec3d2878f0fb207cc0fa835d11a63e5c10f435d86ba21647cb87fa86bb14c41ae88c911ae2024332852b112215541d984ab0d5217ec32580bf04460e4c7ba81e086bb3e5c40c431184463b82160c08b03910ace3788090853f14ec1ec865b02c60acc1ab82ff1ed10a5628e80ac8447035c1e5420987760f940b641058402088c14a820910ca0414100829f12120b0440a8f970c9623341e086d507722262160c201053e2424296853b09d2105420d8417058207c44668ed7026e134c3c2878d062213c41da81591daa01fc5dc429f879208046e9848d0f2a192c40a86eb03e22332082c201044608244328295099213a420a810506ba305c14f852d12120f2432583c7102a32ac0f88163034a2334459836b1a5d0f1e1e48da91cca370c1bbc113201d0d7620a8ba6820b0804104829506ba14b44848201082e106470e88150346041407a8fda86bb14ec160c4150836105c0d181a906ba13c2104c295082a0ddc5d3829506ee13242748417078e2ee4160820915fd0f1e14a8377082e0ed4104c529082a106c20b81a303520d7410442c7858e1fa21dacbb908c62bfa1bbc529053f14ec34a841508360a7a160c0690886142214fc31106ee1e141604295844621a414f829512290e3e77080c7082e106429884a8868f0644054429f850607cc0fa829f103e3e5c46e42c1833a134a14fc52903ea14c436884150836105c73e815904121e3c37d87870f4a134c2aa81370dca12c45668808852b1b3430890130ca6106c20b84190a7213bc3c986fd1dbe12a2141c20112090a0673e8dd31b52062c7704223853e08040f481e51212387440a420187f608041ee838f080e088c14a841708320a0447482c10776192c40f80cb1b3e3f6c461816117fe2122140c38f080e381c1a38280840308041fd853b07ba0e3c2038223052a105420d814f1dae3e5c09b828310b61fec1da84d310460f1c3c54283880e3b5c09b820107f6088c20a841b03860c443c284d284030fec29d838f080e105c20c82010f0a1e0425280c70fce21a47cb82828403088c29684070402243a201cf9d117d0fee1fd88fc876b101c11184150836105c76b83bb026e2ffc26987850f1a0c4427781c30cb621521c7c4ab1c82101a1a3c6110ca60e3a188c41b08321a5429d87968447088c18883471f2223721c7c41b082e106429c84a31fb213ba0fec41b082e07f2111c3470846088c7da88f884471bbc31783bb052a105c20c8fb10aba1584160884911d214bc25582230f261dfc37e83b5094a207c0678f3f11190d1e203814f08461074377841b082e0e3c42e8665077618bc4288f4b104621540b183d9068e1d6c278438f8dde0a542018e4109560eec3178f9b1e960e3c46f44039c8212ac21186ef052a106420180cb03ca1d9c6cf8f9d1061108e1fd88ed029e18bc42f883b03ca3cbc407441d87f614ec2a1814f10bd0e3e1f1838e881b1ba480e42838a820a0a1fdc54507f5101e18888d288073cbc40c43fb8aba0f7618886ef11a50dde20d841706ed0b567708ed905a90f2e069808b159902c605880290862138a188c311052a3dcc1888841059e079c43443a58002149a188c819074a3e4448a831103d621a2188c29511ca12bc20c85491b42407445c86d1081222241f780c51fae031c47e83110f063cea1e3c77f07690f0e20a841b1ca218e471341fd83fa3c521dac415082e01f422e43a5908207c440c43a39e02134a1c7c4191156220c0678d9f1e6e23b21c4c6e30d990a5625a82951c7621a21bfc2dd1c350dde0fe878f09e10d763c782c78f0e134a160c14f10e10a5614a86e906410a5625a82950ac10a7e29e81c308361064126829e8567106c20b865b09e90a56377829503ce234a14fc78f04450a5625a8e4111a60a542b084bb03d6206214ac54103d61b4448786930386106c20c8841103212ec04b8dab0ab6) (q (ReplayFast.packedGroup 6 0x77c0c380e4888719e4506444180d2141a0bbc177005110fe21784388877286c3698a18887324dc0f4892a886b24c40f4891c886305dc09e81bc805700ac4c3442f8aa2390a211c085074d10663758f78812700a40498fc2871f261c369898485c7279c36989e48537184400d41c5878a36340e281ca84ef0d5c1714155871e0e3410281571bae36ac7db829b011b0e146d4813d1bae0554046820082af0e343758204825b00640068156803f007c0968276860f1bac83f4205840a108c4bf4207844e0dc41834205883210341c640c1818200a2054c205040e02a2215d08b0225108e2118aba84db0fbc13683c504e2109c1df80e5022241ac0f04427827a072a1c6c38d15b910562b98ecc87bb155c25a83a4871b10541c683dd07c63eec1c743dd882a0e340a7897f1f2203a407383dd088231da1c6c38f082a0e3455d8427084625fa213c54907de07840ef80dd210e044220ec393208d0e3620e838d07962aea1c6c41d12fe363c1c68a40884707ac50a441d9f22105620a841995b6106455d43b587a60ed220dc42f092d09c61e28270883307dc4bf441595b625fc0f6841487030e047a344178402375a20aca15071e10266eb90871dae02e409e840782223d8410044039b923942054c00b01510fee6eb90871dae02e409e8111077d0f7606580cd13e90f563109024871f0e3c4ed43cb8daa2b7a054c0a90f31002e054800a878f02a437a438f871e07c44bf438f93b60e3c4bf81e5142907661e081d8871f0e3c0a78aba876b0f3c53542e187aa0b821d1c0e521150e7e36c8aba871f2b6c4ed81f312fd0e365348f6b15bd0d1e1f386e51f410b36372834683b307340e5804707d607640518e54858f1b947ab429f818e389214acda9027a374c7f283bf01720442149c6ef1e950a0e217846e84a7175c129427f870a06f2129cddd088a01bc753421f87da19c4367402387ca153413f8022840705fc10041c5838a054c053818b01c601bc10141e38a9a03840f142098dee13d2047c08f1ba6080605c80c30051063e1aa823682f30b54280414d87e6063a0a3cacd017e421c09e8178814f153426081dd03c20874070839f014d04e61338076815302a410f8283027223f41008147029a1fdc10481ed104508260a3814d0fee1b4c2a681f7106a0f94104906710720ed407b882c829b1b4c0a68253203e3f5c1c98d8b052623241da8dab11210a4e7eb83931b1607dc40683b5045e20020a6c69f03de07b4404814d1dad094e3fd81f710b218bc42e83b51b5621420a3cacd0da614d434a81371f2e0a7c0278253028e0ed414a82cd0f0a0e340e187e50d7e0b1c0a4813d05262142163c8230842185c4144253828a052c129429f826e0a7c0a38fbf028a054c129c83503de208c2a6835d03ba094c10e429f882a2e9c1664147919220e40f78147027a2174149c35d1fb9080647e82010da607a40f98f970ff615341f29067041220341da80f7100108063698201076a07d40f9889100422022100c20103ea2322100c6950a561b4c0f488fd0d3e14d435a8201083610640fa81f30cca216440488911fc2108479583b3114e220443b83d905fe099c3be86f117b504e605488fd053e087c14182c7121e0a4c4348647038614d434a884111e60b9c1d1813911390b1e487829f0506234c0fb81f51c3a1fda14fc29f1b52243a14fc3cb11a6052c09b80a9058e087c14188fd0a6a1ad434a901f071e0a7c1e3886c871f087c1418535071d0f1e0e183a2858f0f2c10f82830a6a02a420a841b058e24046d48f8d026e23b429484d30f0e1e8c2aa84b1078d0b1e20c83dd028e04f41fd82c710d2407c0be83bf110212c420443fb87ba052c09b85350d2a070c0f683a3101a3e5c46443dd9b523b5c46b43cb843e0a0c36b80a903ee07bc1638901078f387440742c7858e21b470e87fa858f3f5c7ee839307de362c0e58147027a0b1c1ae87fc858f105420d8137028e04f41ae880d0a520b1c74842cd883610642968f01052b105420d852d09a50a4e2a6802307ca374c6d4827f8316077a129c0b501c1087e0548915043e080448281ef11fa21a41f98fd703ea2102117c17d02920a4a0a1c4c5030e050c769421f91fa0b34469414d8292052c1008815101a20041da82ed04fd04160ba817f00c102a60828201015240547cb80bf1b5607346e98acd210e0e541c9813d02f2053443289090a7223bc44c81c3045d053609b821f029a216436c825282f307341c9835d03b608740bc829502210d7606b80d30051094e20d885d006a21420a6c531026e105420d841710da23dc46b818f0a52134c48c835d0f0a1a540a6878d0ca6196c27888bf02b20dd41a6421f8a62087c0f788d6843f070c0f783c68153041410f8253015218bc1e581ed03de20221e5c0a90c5e094c1e583c303ee21621e1c14b07850f2e0a587fb0787362c84383c28153094c29883cb07f60f7440687fb1b5620041da86d10db209fc054880887bb094c1e583dd10ba363c843887903ee232476b8dd7027a02e40888e7d077e23e414f8f6b11050f76129853107960fec2958531082a106c20b84191b56421c0fb840311220f7442844038a620ed411786390aa62f5420a841708062f1c5dc845f174d100e20a87ab174d0fee43688f7103a0fec0fb88d687f7421c29484150836105c20c83dd9dae) (ReplayFast.packedGroup 6 0x9c2184c1490a063eba138ca4d0006008421a425380421042001c00304a636ac52642538006094c0108a4c84a71274001c2531f2e000a069c271078a109c6d090670bf20e7418481c7074e40947548f248007363c069895d0006034c1bb86d107aa0e04541437786ee000c06983d505da2a0a1bbc0030812034c1ea8a871ed6289a129c0d307aa2a0a087ce49025a3912001cd8f000501c654986d31521014600790a28007034c1ea8a8307060f540698a830776008c6eb8dc301723b5c02881550006106c129825f021e3b54038812b02260652028c377003f417c76a400380a2000c1dd83e51bae370c8238ed704323f4c28d8571003e3b9a129c5510bde17ac18f84bd087a26d412984371aad106e1f2833280db01b470b425383e6256207bc2531dc64092069c0d30a9e0fcc83380f681a736ac01083d501a61b440c883d50836034e1b284dd01a50d9626689c681a7034c1b289cb1246363c7b5899a86cb1334069c3b701a6279c011892b071a199407b8d8f06ca0a5c7b5899d04662662069c3b70996199401180f7071a0d9474881f30fd61bec04080d312f50d961f283651066385a011ced7004607321eac3d5028e12da16ac49505aa3a5a25bc55f03ea26d220dc6d1210211b21aec6d913c9035e25b80d706ba018420d455f80420f522a9c65b1e761e4480543d583ee14e46d5895c82d339f40b98ee10542153c34c83c302d202ae0558527098e15ec2c0866107a914e60fa81f7125514560fa81f7123d13664dd89e30cb6276206ad087159a192c09e839520e6035224bc6d10c9e126223cc3db1ea509f617f83b10ee609f43a7831a88ef07047f1868e84fb1a4c3b887730eca1f64844421387be150c0e186930d7e084c3f4827d0df10c9e0ac832685130be4144430f9d0e15bc6e8428985122afa186c16b0d820e2a165c17521410b261d98da6853f17ec7ba4289951e387457082f705e20a2416482d705960d541ad8a4314da2784552826720860a7c57142cb875629b41e78e1b046e1dc456b87e506223a44571428985920b5c17b82f108ee0d6c1aa8acd026e192c1c98395017e27dc34983ab1486285c536830f0102278413381c31ca218e4296866f0fae1f743f08adb0eca1e2429e84bf061a1dac26c828908f21094165447793ee08dc18740d580520354845431d86ea0d341ca864a861f2b5c28a901513c10b265478e1d09321b4416b82f705e20b2473e86cd2026193c0ac86110ca640c45218a6d154a099c3cf87590e8a425a164ce1d15c20bc417b83ab1c3a126436882d70d26290c50b8a6d092e070c133830f06e60fb4164430f85ee290c1788a6d04ce285c0e184970d260eac040847707fa0bfc4f08765202a2b343a68ad7026e18e418e40a78446029a144c6931f4e0c3c3ef8288826b0e5409a4199802200340cc4537822a3b8228ccea91d32194228acabf08ef079c50b430581a61e440b840d38a76034a0a0c30502823d8a131c47700a2098a070c54d01c1068e0d181af034a300a0d1cc15034632a2264c4bf09911116222868a843f3aa410f404987923e64024428b8dee0e2a0e9c26705b21d4c3a7873f0ee60a2c0e9823a8a1f0fe46a040bd878a09c405e81c7023f047c09e80d88a170f4c3bb450985fe0d5483a429f9b423f7c297829e820b374c1c38095020a06fa282cfcd0296140e08281bc85fb0fb4856422d87fe08b20fcc1f91a510b2633586c91f3e184429780cf1e421c8417e89c4845b0ff468341f987f234fa081c089005101561ba866b045a025417882c9044e3f2c12c805503f20354081802889ff013c00a411f812a0bc408f44fd8a8a3ce227dc0cd0196262a278c0cb071513be79d8d93071513ae26085490f3a031406e81e101164134160446584ce0b64712407784ce0b642a18076841f152473e83f3041e0d2423240778c2e01da0b6c3c502d913864e386d513c9137e368864e89bb1bac0c844c99e76058c26444d78fd61bec6d74207840e09cc01444d3877642c21cfc3bb1e7d07f61cf8abc81c70edc7a540d382c6196c6d740ad83fa02b406980e30582022c1ca80bb00c2044c7b142e185ba261212dc25b1fe5085e0b182e08207085c08144d185be2922266c1f312dd132e0f989868993196c7bd42338cb608ca257c9e70dae271a174c6d105d212621d6c3ad075624fa254ca490dae28ea253c96f0dae261a252c22704bd128e0a9814501b3035406c80288943282436b8a1a80ef033c03b449d935a07cc4a84435886a07b40f9898a87bb1b4479843258c2e286a130c6d107b9096e13080ed04b50c7e25882d2840f0c9418f405587d2081a018c03100a91266236862c88c30f442304347876e0d1a24bc3cf07a227e2151c1ef03ea264a11dc3ad0475077615189c6814f153405380bb0439038607081dc88470d7410e42a383d22822130ca5d05b628ea12dcfc705be2892024c219009a0124151404384b60984021809c86130c24211448f834e32c2242c0cd05d511be4b786d9130911b623686d70db22b9a236cac70da62b12233c0cb019a27ca231c4c10a0201cc73b446187a60f34502445f9bce33ca181c3c50395060e1818de703050c7e001831e88bb11744df8355136d11761ac835b14fd05de7288ab4818306040bb40b7816e0302223c06921510e761ce9067010907862a683ef03c2))) (q (ReplayFast.packedGroup 6 0x1b44111839f1412047c0f480ba823f02fc843811f1599088e2a8832d0da20e7c0edce1d093100e60d68039003226d201cc1ad05fa00e41888acd01b704dc142403985fa2b3409b80391f2e13a40d681db04ba036a0edc2fd159a04dc01c864b0726363c7cb853109d206b411181db04bb05644e980ad04b90bf60d68e1d13c9088e0638223133a270c4d3846513ad0bce4e481ef13290b4e0d68992850b00e44e942718a9e0bf212ec9db138e279c129c233010108a602480031319086619289f8842b185c52e41ad9e5600c20bac3d7061905b629681ac82d30eac16941098cca085205ac54902d9024e1dd82f280470eec011408984e2292a024c30b016900c6044862f006100d66e58218806300d4018830103da251a01ac175006300d40f68030806b00d4180897a806b00c401a8301009207b40448385021205a44bf8431012505a612e8038809300c4024830103da2612018c089060200c449b82ed14360abc7b589f88127421c6eb80b90125012601a808900321bac1c283bd0092374c7cd8f9306c60f8c2468168806b0c041428089006200643b38361063e07b425982530452144c12e803484a70a14129431f803200c404482ed06c224ec4c2831f04510d864fe81ed12b90a160448019011b012404640ff81fe17cc142848281ff335407f8d1e865733ac6a48e9319550c6e25b81c086033e5c044409b8bde026a169c3cd20510aae1ba850484c70dc425240a98636195c054409b870e026c13141cf872a073a129c0311431048624484e282070e4c7774089820602241d380311412040e044803101b307bc1ea40899c3a405406c8ab7006214cc566813d026e421c05f801902062b1455a8121150618e472887dd0f12094c26d84252176124423e847b0052183c044806f0b4a11c42224253a02a036455a853304510486255822904a5040e06c85330c960e5c566813d210e387405f9015020612ac1298ac504522ad206cc031202a38740f7839d0c960e5c1d48acd027a04dc84380bf00320c0406c82ab20b20b4c50787dd0f1227f431c837b0242144c26a412186a600c480a8a0f0c960ea470e839d05a61f843b78121097a1d9c8438acd027a036405f80971c3a40540188019037e401423e84931faa0caa090c4ab1c11040e74f810302410c0601881ef1d3e00a4044812109560c02169c01905a50c0629983010fc21dbc7048a0e86030e7400c8a1905a71a9c507863913f90b0e04a90b482eb00c44f7414182ea0502155c37713f1094e00c8a8284670bfc1aa82c280630f0c0184169813617bc12f8dd908e5050e1d581428063037c01840f39b5a020206fc147026a05a2018c23301e604d4018840901bd08ce0188ad881e700c40a3897a81bf07dc52c8f6b146d00c60a3813500623f747eb90af072607341008063070e3752018c03101be051c0aa9087046603cc12983bb1bae109c05c840684a704d400184b10a6a14a4114808714bd03ce25f8135000603cc76b8295130908ce0fb83f701e704d42a880e904b60bec3788d2b011f185c4a84031a10e037c0a38da91ba604f405c8201022200c40aa8fdd00c601bc6ea85071f16110a018c535097e00c40478da9026e374c09a85291eba096c17d84b10aaa1e8c3c384d50c6a0d842458d18811f3d744b7403183ee04d400183ab07a60fdc25f90871ba602e40888da9027a080409b8019009214d4294825b05f6050c07987e90fde1fc43c3876f0dfe13542aa84010c6a0b4c2568353011e00c2079c0f30102194c1ba806d069d04d6843813502e60e8c088413587de0efc0ef813d084e146c09a42118776371206fc14701be3f747eb80f1215e0e4c0e68201070e40b206fc0190a66084406f823304a50a5609b803484a714cc0aa8003097e2b9c1148035096204dc76b897284673d7456340df87f60a544b98a8701be2b22108c1f7130d074e2018f3a8373099c16c83ab06aa074c11d82a50ee618d439e904f06c1050e1aa850a821300644ae40df896208a200cc6651b56037c294852b0042006417389d503e625f206fc1091b56008400cc665061602d420880eb042a050c6d8852f0a9e006406f8e17040a0efc0ac81b9042207cc4b98961099225aa108c923139626e411989c2837307d40fb892704a624b2084c30b016a08441a3830b1b5602d40dc83b7004614cc0aa8665021210f40f9898712f6132404042758fca081e79d808082130de41f183b7060209d408482ab040d10f614b89e70a6615543d087e5087906e618580b5076e06e41bc82f2888b12b43b341b99b5606e2119c4b104650cae04d85ef037e111481c40319a0a32846078cc50062348a10ace65022d08461bc8214840f0edc1f783011f020844195908d040d10f679d89bc885b11446ad4381985230042768c1a86bb32c42768d5683c71c4c11240f780e603da0a1c3ef028636c4072908b03c506e60dc81ed0871094e2a989208373264c12981e90879052627d87da827f10b418f40bb86ba271a05acdab0701018609f81491f5e02d405d8061018202240dc4381893a0e047cb81e903da24aa24ecdab093912f62568e08896f062c0df449d8702000c21ecf970aa2390c49b443594121b6450c43d583ee24da1c0c00307010e9e0f6896e870300841c0439d8a5614a450843819b5610421bbca0905b227ba138ca4d1b56) (q (ReplayFast.packedGroup 6 0x50410181bc819303244fc80c9027e03fc00981c30a7a05341dd862f1f6a29cc53284bf0dde2ffc0ff80811f5205ac32d838b0e3a1c7c12686fb093e13d2064c13f01fe03240c38fb51e7208d407381ff064a31da0c3ca09019304fc07f80130d26070c06483db029a0eec7da86ef17fe363c04082ff07161c7485b82ad1491053607f8f91011a2b1a09fc93712a2070c07f8013076625bc1dd8fb50dde2ffc6c78987011e006c133831912cd03fe0018a17000629b400180ff0c5e2afa07fc013017600c406b800307b6032429e80910da212fc72887d70e3607540ac829504fd02ee00189808027004c05d80ff026307ac50c40ff8176261206cc00314d902ee19480030026285c053c00303d6260200dc2ad1281004e05380bb009229c400980a7017601241dd80d917fe286430b801b1f522aaa06cc0a70dde02ee00180a700262b8400183bb06d602ea06bc00315ad02ee001894f126a1bac5ff82ad12c9029e009808d9b1e096c17d80878d6a039c074821518c6119c49986b501d225340478fac80e3099c17540199e4a0fd2009c01305da2b9c00c80498dda366c72040138006004c56380030dbe1b74001809112d900e60018ae28063000c55f401980060dac4c1401395823e445644003806200640c8800303ea07bc01080130452061c4c64013803200c40c8800303ea07bc0a68049003200c40c8800303ea021c0468013014e276a009c0710032363c05f80130a6a00c40c8800303ea269c4e8899d0a9a00e2046c0130032064400181f500e2394431c87d70fba1f943a88e910175021e0c882a30005012603880191b1e02fc70e80130a6a00c40c8800303ea0fdc17989dd134610842a689af007308740638464802700c403880190322000c0fa81ef0026265c4ef8e1d00422b340538fe113d226dc09b89d7137e11740b6403180e200640c8800303ea07bc01c89928033000c0c885388007000c1578003035a073c2108abb00e2006454180310342073c0d680d900e20ee41a08ab5015a2a5a001c191006207747cb80490d3e07a41f2802300060e341d98531010e07cc07f903d011a035c098895081af14ac03887e90fde1f643b786a90aaa17ec255813e810f07a40118f9701ae26b414b869f071a14c42958071010d07a67cb843e83bb03640188a5d002601c407485510d3e1bc430b8d84839f13340d041ad832207720cac17b06da375c00f81be8063065401881f303222792018c1ad032a00c4183842e835b06540f981a1938e06460388190832b06540d08f97130906865628195832a0c1c0188e1d087d065670e896e806301c420c8030830f10844d9417981ba422a061c3e9044e05e47ca80c302a6073a0bcc373034210ac7e4414d932610844ed413180e23a42087c17b0bd103fe1f283bb1bae3b5c6e1810e81b3004c56340d78026279a046c987002701c400c801301ae02341968002811b01c406b81ad002602340f781f51319023603880d7035a004c04689fb03d226c206bc01300e2363c018851500e2004c0468d8f0062255c0f989b081a70e54142401b819604c2009c0710026034c0d680bf03ea2b3470e8d8f01b2153c1cd8e7d00723b840a6812b009e276c334801b061e035c290817881b3004c0f781f500e20b4c069c01301b2034c29c40f785be27ba06cc0d900270c2c03881ed035a02fc07b854b0cd2004c0fb8281073639f4770801b1b1e2b340c3830f1bfe035c16a40138cd2152c34c84c11bea140423d847d08c6004c04585d3140e0a9a07bc07103da02fc0d6830b011a07dc2a783f305020c441cd8e7d1dc2419c6c78acd01ee04ac72481951bfe01040268271043e0c3c26380d7217617dc29b862101fe418c75e8a3483ef01c40f681ad011a07720f6c08d03da034c1b241ed811a01c420881919b1e00c2069c3f30a9e0c2c34c8071006209b4069411f92560b7c4d040bb80e200e44d48acd1fc204dc15289a4811b1b941f384d280e31b440468071017611b4840822280e301c417380710da207f408f81910875047e08f81fd03da0e3a038c1f700e20c1c04689fc80e307dc0468071059a27f20fbc1ed011a047c4ae408d811a02ec0fb84a90da2183423641f7817602340fb84af03e60a620fbc0bb011a0b8c250827908da047c36882991f2604d417d825b1ba6122c0fb80e9158e2974258824485c707b414cc08d0176047c253408d85c60a6404686d10aa2424a171c08d05c6047c368829920fe07a449b42e3823e24aa14cc08d0176047c1c781f305c5023617e830b0da23d5c14c808c85fb02ec08f86d1071e0e147a381ed08750a1610081cc8263033c4a940bb826207b40fb80bb03fa0a0450441318176047c368828503de04c449b428583fa047c4b740bb83fa047c23781ed03e610d406f80ba83fb0b340fe82ed085d07f608f82ed0871047e1ee8e1d0da2154424c811f03fa3f3c1c9864a83fb07f436c8adc84474174541411f9c3a088c7cb80bb0aa2126408f831105f9047e1118f970176154424c811f009213a4368828505fb07a421a42859cfa193c566825d86be3922111c6d104463ccc23642239f2e051c21a81ef1f2e051c21a8dab202a2ad455b8a83158a12fc56681370c960e4c7cb811f0c72297426a80cf0f0a1c6c23c838b02b20204335831c823f38743688223073e047c0f78434823f) (ReplayFast.packedGroup 6 0x55400985450aba1ba43688e691f22378c0c1808303d603dc0f58461026227f4507818f0101020e26080f28027004c0f58003000a05541508a168027004c036c0030565004e002815500263f740364013800636a409e8dd3000a05541008091205a19f4009405da10e06ec0e480b9018100d60a58fcd086206f40c0820080330f1404280b70539004e0c0806f0a0d00166d58013011a3ef40028013026a2a0c02e895c800b02340098fbd011a3e4400280c9203a15742b0851b1b1e366c19080f301be006404186d5006903ce0a581211f99037e563808112de2ad45048ab11e7a032c1454019830e064400c40c9800a02347c880130da21ba409a8d8f01be052c7e680ff0c6a1a0c0de815901e6094c0468f91000a1b443748013026a363c06f8d8b07523f340a580ff0c6a1a0c0de81c100ca0804261839909c63a3c29780f302b22b14040865b1e7603243f5850d0df613ca079cac7030e02041aa898703d603ca07fc4e509ce146c244855a81bf02346c78013026a1ba436880051f22006406f80358222004c09a8d8f027e00d206fc08d1f22001436886e9002604d46c780ff003300642308187130e0204268835503d6050200cc01315322b2455c897301be0064728413f82e6081a01ac035022302040f580f7028503fe562817704ea1f5a01ac9690a1224e2002c0ff027e023419085611b36421c6c7855d0a3a0dd400983e91e9a3e442748fcb044e36740888029039207341398137072a394c1a587af006a05ec13185ed0cee10cc24a85fb02fe065400286d5010704c44c24005800a020a0cacad1000a061c0c8c0a703d6261a0c3c98903d628720bfcac505922ad20bdc24908ed00d6168803504b104fe07f808d002613a48438d8f06ea3d347e58d9d022200a40e481cd08fa0e5409f41738fd21f64728897a827f0fa41138e5306961ebc33d863104be098414641119f9604fa087c517041103ce2308a0513e20b7c00e40df826a282a046c01304220232069c0030121023601880bb0006004c09a9076810f0e2c84a833e8093000c521401d8766100411c851104f900663eb871b09e1004e6d58013149a00746d580130032053c1dd8fb907c201244fe8059855a29ea00cc01d1b56004c0248019203a363c368895d1ed628aa00ccd8f00b2012400c8dab0026023436a81eb1ed627b202ccdab00262572024c01d1f2236ac0098a92803300747c88dab002600640a783bb1f720f840248a9513fe0ab453e401981a600747c88dab00260064206901d1b1e2a5483c8a2c8033034c00e8f911b56004c04383c51b1a01640e580f3078a1a5c374863f1f260a4400c408781be034c0098dab04b60bec043805d83d627f202cc3751b5601740bf81bf00ce0d3c336805901e727fc0f58a8480b31ba402c40df81a600747c88dab002628040f58a8681a700746d580130652257a066c00315c1032683286a680db07ac015401d802636ac00dc003151d004e009801d1e9a053c00d80c9203a3e446c786d104b602bc0a58a5914ce050c528401b803a004c0a78f4d09d201b46c780cd00364074368825b015e052c56c81431541006e0668d8f0026006c00e814f1e9a4074368825b01e50336009801d029e0324057814b1569032600e8013203a1b4400d84bf052a02be2a481c9083a072a00ec003003600744a780af14b6032452980cd14de1b540a18f3b05be1fa451187d91bc2394453140cd81be004a064c0030026006c34f80af003a253c82182b2815f000c00e801b002618bc1f28a6305da29bc0578a531f361b440e940af832a004a055c2db04ce121200ec00300361a7c009801d07ee02ac15989808157000c1e790431cfa3b840ac80c70176024416e80810da236b40b487710e821d543cf8653204a184472f8ad71bc2290a00ec00300361a7c009801d01760acc048862f0da2065404080391e761fa43ec8e5101ad007600182ed157d006e009801b003a3d340a7840d203a3e446c78a5714be1b4453a825b028500760018a6d0037006c009801d1e9a053c206901d1f221b4456282dd1b1e2b9c0a18f6b146501b673e817307e63b8434c8549208e40ac7e680aa803b000c00d8013003a0b7406480af15ca363c5228267019a0bac329865b154e0fac0bd8375021e0d34165806d01a502be00180131ba602bc6d4813d026e3f9416e80910da2363c05c82010222061c0c881431ed628ba0c8c003148e06e455441879fbe0dd472340c98026000c1408ae0803b000c00e8ae100063d74561800301221b446c78f6b1471007600182ed05022b0200dc0030026006c4a9840d129d006e00d80bb00263d34206901d1f2225a417086d10286262200dc0130176053c20689708027006c0648013003a00ac6f086331f22029c50d814301fe280a00ec01b0192004c0158f91014e00744fc40a78daa286a00ec0c9014e0b74009801b00563e441fb83b3030e0dfc0b4835303220bec073832501d200720c8c05d1b3a280a0c3c7730fb2394450740a7803624da015c003142d006e06481eb12a2004c06480a703d63e440c8802b0192029c6f081eb1f2203fc4c38077003503fe0a581c906ea03fa015c0c903d603240098187032200ac4a841918daa261a015c18712f600ac009418780063e444c0414d83860ecc34982ff07220e2a0a0c237142504fe6ce820081ff)))) (q (q (ReplayFast.packedGroup 6 0x2066778cfd09da326a038ca09158e0f6c2a080cf03aa185c828405d814e2862023d0231eed010e11681f8806b07c400e40239c3a033200ec01d130a02ec37480bb006a407449b401d817601744b7801d0daa3e444c3401d803a25fc02e896f017600d449b8549000a24ac011801b077225ec2ae8f8f130e0f4c29d834112ce0fac72a906703be010c35f808f01ba0244160808b007e012c12a868309cd010e00e897f000a24ac011801b077225ec01a8937017615247c789870682259c1f580b5128e419c02e896f07a60d6c1d787f10dfe08ec200895105ae378c061822706e6426c0214023803a25fc002892b00ba25bc01a893701760764023866512ce261c4bd865b02c6008a00ec01d00361994038852d12f501c600e801b017600d449b8349130e3bc40a881e112a23a4401a8937003a006c05d8ef102a2078402e896f00e20d244c383d3075e1fa43f887d90dfe0cbc35484010c6a17ec16b83a104b5007601a89371fc2259c05d805d12de0d5400e897b04ee05b4495813701e202ba00ec035126e071402e808104b60072040c035126e13ac05d401d928e130405d8035126e15242ad855d00ba25bc7f0896706aa0d244c383d3003a18d47a2847f04c101c601a8937017607646d5896706b224aa02ec035000624da01ac0bb00e224ac01a800509fa25fa01ac96f00e224ac02e830b1b1e00d44a3407180e202ec0408fb5130d0206040897f00ba0eec05186d11e96259c17f83571322182404740a381760d044b3808987760a4a040c0bb03ce25bc3778f37017501c60f3896e80bb006c6d5805d12de079c495405d81761bbc1db837908160f8c4a88347130e038c79b8967055a25fa023cdab0a8e0fcc8338108804714ec26b8f7e802f0bbc00b80d8803f15bc2bc401785f20bbc4a8800313f207944d6800509fa29a200ac2db0091000e01183e5029e3e5c0aa8005002a02046c7801f002e40ac2a78047026202dc07b8003015604fa023c081002a3e5c0aa814f008e017409e81350cb6185c0b883050fd6044c3ab8665042e03fa02ec04707ca02047cb8155000a005400f8017205614bc0ac814f00ba1b440388089024101c602e86d1008e363c00a8f9702aa053c30b8f6b01920d0418281030cca028a023c14f07ca02047cb8155000a005400f80172056153c01c401f823a3b540638e7d1b1e020400a8f9702aa00140a782d7003e04c407b800300e204fa00fc0811f2e375c00f8e7d029e011c20280e90286068a051cf6b0181022632d83411e7602243f586650df636bc0884047808e01760a780d2808f0f9476a80c71cfa363c04080151f2e0554002814f077602dc09e80df026a017402382670cb61b447d582ea808f020400a8f9702aa00140a78135008e017430b866501450206177841b06f20202051c3050225020677586d1002a3e5c0aa8005029e0b34079803900360d040404047816e04f407f834100b900560a58e7d1f2e053c1dd8d8f002a3d2c368803901b201247b580ba802b052c76a8dd701463b5c02383bb01ca00541628f4e829706140c48416823b0e0c20d401587ca047483d81df002a3b5a08ec3e50776147c6f68ed681731b4406980ba81530474172405988d60114219401b803601644fe814f150602e44da80a903e22572054c01b00b227f42a480a8817301644fe801b017225740a780128173006c02c89fd0a9202e42ae4003800613620a1c003214905060018288827f000c4cf413d8006259209ac003129d04c600189aa8243000c5294113800625e2088c00314c504160018ada8207000c51440ff8006256a07bc00313c503ce00189e081bf000c4a240c9800628ba060c003147d02de00189288163000c552405d8006260a02cc003151e016454685450aba1bbc05b405980062a3c02c8f911525016606089b5000a02e402e8105018226d400280b900ba01645418d8f14562a4405886d500ee2932058c0b100090176001805915062a3c06089b5000a29ec06483c915221b5479d87eb0df60c8480a805c819303044da864b000901660018a8f018226d40028fb507760e7c5498bff00b22932060c003151e079c0f28a831e5e257205bca83016e079c4da40b980062a3c0a389fd0dde02de05c9015016d02e6009895c816f000c54786e915222a2c29686e315262a0c3688f2b145601dc52680a90a8a155c54680b70fae42e405f829e816f1f9479d8a7b01630dd406a40a980063ddc547409181ba044a009cdab0025021e0b5871b0eaa021a046c159058501765458a891e7a29ea01ac05d000a055404285450aba1b447c880131b1e0eb44ae80350106378c0c18461130e02041aa82ff126e25ec11b816d0a5a0b5c12d8213026e18440e481030395017602e801313090216001801313010176009800502aa0ac405d40139b1e004c51d808d0106004c02e8a08810700140aa8545010a157202ec00502aa00d404685451bc6060c2ae86d11f22004c04181c315060ec45628693158e0f7c04082ff01962ad446786391ca21f5c3ee871b0fca1d943a8833b1efa3ecc134826b02ce059419c85c1015100d60a58e670982362c7e6805d072a02e401a81b51f8202c433c8440811b004c018408380060ca455f4013800a055400985450aba020c042cfdd02fa3f5c07890af07260734100806f1f1640b2041cd8f000a) (q (ReplayFast.packedGroup 6 0x81208acc4301aa3112002c00502a9044e6f18014822315146fa40278ab2009a087c025067a1f3a084cead00fe0492082c0150a92046c08a821c8207329c69884ed1a750066020812b00ca0062061c0c3157503fe2a38f7681fb001479b815481ef35846b780d31a9d022e7c58f3680f7022c023405d80ba2822030c07b00c103ce22c806081e3115c03040e588aa018203cc07900c1038e229806081bf114403040d9889e018206bc44d00c10356225806081a7112403040cf88b6018202fc5bf00bd011e25c8046819b0e1c17a401381da004a02cc5a700b1032e0068282819307240208da481870f2c56e40c1840a191c1c640bd83ce2aea053c0a71a6502ee6c782fa8173055c1028fb7071902d62b08014806b00d404840b1981606bc67440af896a023203ec07d00c1008e0018dd7017e02bc0588e41095612d403080231326150c06580b50da23cdc0aa865b086e05ac6cf810f071502d601180031326032c05880af1bae02fc27e84ef02a902c67da89e6815f02244de40ad823e271a055c1a91849029e2478c1c81470c6c093407194ba01c450481611575024e21b8060811b11d40578060810f3af403040859e6e0052041c6ef00290186030876700062ac2036cf91002901863b3806100d70b3c00a40618ece0054041897503e2273a02bce690029015677c80148093156c00a40438a8a005201ccf35002900c610582870e521efc0b7402b8392072c83080631cad005e73e806b1dc100560218057002a03cc02a80b10056036400b801d0062012401c80610682108408240498056036400b801d065a00c60188015014603ca015c02b002a3cac055801c80570154018805706160054079804903ce00ac03680850da2034c00e8e1d05d239f4566831104b9021601880550162015c00a80f300920b640f3802b00da0fcc2a783cd06ae08ec3b887410eaa021c08282170ca640943088084810f1dc43a0803100aa02c400a80f300920b640f3802b00da0fcc2a783cd053602168108e5e80db00c402a80b100ae005407982d904ce0aa41d583570072018411d877102860af2030c1db0171015e00d801700420072021c01700473e5c00e4017815600561c38015003a005c0108140802b005406986e50045005e0308017004703b4060802b017603b40424017803a005c030803100460ebc349805501620f3400a82ff06aa010c3688f2b009202343eb87dd0fc61d4437f8169047603641f8832d0056070c3b2826504f6021c31a8639020a399c06b404380c200c402a80b106aa00540218d0f1e56012416c80d900ae0cb4015405780c200c402a80b106aa010c7958049173a343c00a805501620d5417f8023075e1a4c1e682d9011a03643eb83f11fa21d940828265010d010e030803107fe0154058801500c200c40a3802b00ae3f44082816b017a01241aa830b0046327c0cc806d00861a8468580bf1fa630ea036c0610062015405883550616008c70e8415202a035c2d586391a15015e00a80610062051c01580d903860154058835505fe008c1e680cf00da015c082814d02ea0ffc15b8d0880db0364011805501620f34308806d1e560122036c3af0d260b641184061858e005600a8105000a3e5c01c8015020a387424c80310a760154058865b1efe1fa43ec808d002f008400d401580aa02c401c83d90d2a005406c80171c3a008c078802b0386150c03680310de212641d78061017a006c0a0804905fe0d54687808d0fae1f743f287650ea23dfc847827a811b008c728901501ad01b600a80d90126005e00a80d9003a03c401581eb0062005c1f18332802b00540638fdd019e00aa00ac2a900da0b5c00a80a702860232053ce1d0da23d5c24c408d80da005470e82a9007203a474887ef0e460234015901f014d023601c808d0675029e01886f10a1d005600e8d8f002901b601c80a700da407c0158543015a007406986d10272363c02440ad815a1b4479940ad8072150c154805501623ecc09c87ed0fde01243a2872305ee0afc19d80e9066a3422036c0a7055200e401880ad00da1bc424c801d01d214fc2328d2b05ee0122056ce1d1f460212053c2a90285015602a80f30156007470e80230042006c053803103ce00ac7f080ad020a035c24b83b8814f0154055801d0042050405383e1066502ae07981f11c86000c0184055814e015436880d3003a387401180ab00360504207803109320ff41ff86c90556035c31c8d0b01aa1462055c0d30156007202acdab00a902ae053830880ab006c05581411b1e008c15580d71ca21f5c3a087e50e36104c01883b30d26029c02480b507da410c01581c307a2015406c82d904ce033c23c83270ec902d605380391d22035406c40ab803a034c04286e50072021400e84131b1e005c7b58048814f0dbc018837501e600d41ba80f3014e0dbc0558e1d004612641b4801b015a3f8406b83b90209029e05a836f014d03060f58030815702ac1b78030815702ac00e80c103e203ca060c0ab07ee0d9c04240ab815602d61ba80f28157028c73e904301e6137c0118e1d07ee0d140c6834320260414055801b077202b406b40af925e02bc05a8c1a817700141178204816f32b469881a7183502d62278c20815f116c21640ab81fa1bc2053c0310147079c0154091842a2b1a047cd39034a32da045cf710361) (ReplayFast.packedGroup 6 0x10940828c228017002c6ba8d4b001600948138def001a396c088847f00ad00965ef8bad0b4e0462005cc23005e009403e807900c2033c6b5800b1bce33dc02184e9019e35ac5e8847f0a4e13dc27c8d7f196a025c0cf862919163abc6be400b80ea33dc2df8c0900fe3b2c65a848918ea35ec62682b90142002a012c0cf1ad600cc03a8cf718123d2403f8cb51afe122463a8025027e3132019c0cf1ad62f440218033098211fc29340339bce33dc2448c4d008613a45e8847f0a4e13dc27c8d7f196a0cf401287350e6e1c641a8812900a6322c63a804f029a0cc2017c5df01e5006e0d581a50035005605f80148037321c3d78cac802b01c4087801b005e011403d816b024600bc04a8077021e02d4041815501fe01ac0528ead002a006c7958acd1c96128c04880d8802b00bc03580a500721ebc052810f016a020c33d8687002a00bc121834f014a11a40388103006602041fc817f152d00e600d802f00b205cc28d84e5021e1a0405a402f821e01c4092801b021e036c084808d0096015405a80710d0e1a0405184e500ee062c053401b821e006c08480388037006c08680468037043c017801b1d42034200dc01b005f043c084817680370224750802f0036126c6a1401b821e0224127802f01ca016c069801b007a02d4340867b0d0e03dc6b1822b02f100be017810f00e234646a3808901ca093c66880c71aae159c05f80ee818f00bc7508088805f03940878d47021e086c063807101e2188c3d9802f1ad10226063808881cb043c0ad845f02b60574072815f1bce33d20afc0c702b63a84044c10f011105760ad8de719d5056e08781770072056c1218cea82b7056c087803902ee034c1218cee82b7043c01c8177048633ca068cc6b18de034c638400b8016056c0ae81e2801707ec00583c70e6e1c44112815f01a1042608780710092010c084418f81d2059c0a98150831b06340c7819101c631cc15a8d7683232fe415a8c24831f357c15a8c6e81af357c06b8d4c812302440f382188193111c21480110191063668e8c0f01c634520c4cc291af2038c6b1418784b60bec0984183830634c20c2ccad1956035465940ab81563232078cd691a3231c47268cf2807300e40788c1701a6306a06bc0d7184903c601c80df01e2350a0c1cd3501aa34ba0c0c0fd012a004c00e405f8b36017a0bfccf9066a0cdc65d417d990e321406a8c8882f70c5453b40d99aee35b406c8d5e82f334c469980d31a5d05de0bb8d471a8603646a4417782ee355c06a8d6882ef034c0728d5a803733440698cce802b006c00a408b81160052013c02700290446088801481ff03fc00a40af815e005203dc07b002900ae0158014808f011c00a4175871200520b9cf77002905c6107801482df098400a416d9e7200520b5cf59002905a67d8801482cf08d400a40c5818a005204fc09f00290596767801482c738ec00a41619c8200520acc5470029055e2a4801482ab1ba400a41538dc600520a8c55d0029053e2ab8014829b15bc21940cb819600720a5c0150a3e1574292852304c103ee00a80010da2107a076c0fb0039021e239808680d301a40328f8a811301c4092404b9cb601c4022804a8047005404480fd002a03b40118fb50006064c17781e5070603a410c808e81fb13f400a40ed802a03b437780fc8197079410c404b8096049a05bc0931ac9029e05b80cb014e037c0d28c12815b035405641478126356a0a2cd050cfa00ca0a1d01d0029050623f804f1cb2396a09acd05035e303a087c4b90029036e03881268187352c6ba80d51ab902f66098d2f01ae34c204dcd4f1ac2035c61340978b8e043a01ccd47183a035c6ab40218da20e9200dc0bd142a10347958a41017a28540018abb007229a416c8f91076a026c56a809715ba030c0108317003502f604b8f2f0179026e04b8f2f157602fc0e4814502a605042a48422812f276c0108f2b00e23dcc25d809a80e30294038809701b604d40a0c1e7142904d60388f9715760296052801481d703ac61140cb995a32c406f8c0080e30bc404b80cb002a3e5c0f384e901b612e415d8e6d0da201c2075c0df1ab9032e06580db01d62862065c021002a036c25c8e6d1436005415d86d1097239b417b869f0196065c04b82d707a614ec00d835b08021dc43f286bf05e2036c10c40cd89c204d204bc0770042025a065c0db1f2e282204bc01509720bdc7688141012e39a4065828d0bde02346ed80cc82833dcc00a413f8e02014a09ecd751aba038c611411b984603ce6a580f31ae9042e6118d4b01ae3572082c0f11a9503ae00a86e90ac2046c6e940db802a041471d40ad99560694697402d805a1f3203bc13500ee036c27080ad1c7e387400e40db80460052056c015021601de00a802300ee007400a89c71c7e0f4c2a48d8f081a268405689e51ed626b407583ef04de05e400d81df02b204f44ed8233137a061410081c90582036a09ec0150a9203ac00d8fe109d626f40c789d280ef00547978d8f134201ac4c9813d138e01dc17889ac827b02fc00a84b9024e008400d864b072a363c4d08acd138e39a403589db0f5e264c28489bd00ee394c4d6413988fe396209bce3f003904d603689e68263347468880d51a2904861c98e9481f7048407d835d1ae1048663c8c5b09da31ba08fcc6b18de0354639411d8126))) (q (q (ReplayFast.packedGroup 5 0x6346eb80150175006600682510482063c333400d801a0e1c03b400d8706005401b8001001a0944125801d000e061c04580190605007600a819b008a02740328a5d02ca079c4fc400d8336000401b8087002200340b38024801b000401b8011010e066c006814f004900360cd8169028600ba000c00107060e1c03f8c09002a059409b400180ae00541c380850cfa1a0c368800100760e0c732801d001a01bc0708136803b0214368800100860e1c0128d8f0cfa1a0c01d8155006e37a400f800b020e13141008520801700540648d8f02aa37a400f800b008637ec27c80210902398c0e4804d00ee005400e807d180a3084612803117e900ee02184c108c636f40d94037870e00da01cc015003900de34380370d0e021201bc01506e60e0c12b867f040a409c00a801d00ee01f41c081430325005600a8071021e02fc093401581320052012c489039a07241e0801b827204ba008cbcf1606038c5dd4009802a08140038151090e056403b80151f26009405b4007800e05dc0878038800f001c0438177021e066c027818302fa06740c28065013a0044191804f06e6060a003c087000e05dc087804b1d4a018c08f80f90039001e0bb810f0262021c00d820504a2060c0038247010e012c0878ea500ce02a41288183007600dc0048e93065603546774037995a03546554009821e021c1288183015200ec00481150916030c04980870096043c75280671a86017c67740098e6237c43bd808700963a940498d43199e165401b80088077021c0258ea500ce334c6ad8d49196633d42d1803d0f521cc43bd8df10013083418581b70259001e0bb810f003608140a380550036021c0988177021e014c02c8d4300b6333c70883130e4a1ca439586230e1a1c5c02e8cad00ca018467785bf000e04540028428800f00ec087813b000e002411080b3055237e2030c131047a021a02ec623010e3a4c11e8cee80b7021c123813080b305dc087801b02390156043813104a2013c0c14053990a0354643401b810e04c4023807704a2060c00d804f835605f200dc13102ee021c0238251030601dc054809f034a32cc056801a809702540c08004808f03f40b0810f000900d604f8e7d099e00d2015c02b00820b9485181648073001403b4033806a01da017c10f1b36363c17d825b005e039c6328d2b01960522017c025019900a6095804d0051009600e81e500b9002e012802f0016037c6b5400b801600940758d58805f002c01280eb183d0096005813d0016042c244800b1aba07245e8810f0282010c04980b88017002c212811b001600bc0128d6a805f043c00e85cf066231d407a8c22804b) (ReplayFast.packedGroup 4 0x2e00680388013002400c80030336044c0a88049181213e40b784810006044c0078c0909f236f40398def00920544160800a8037001409b40198072003403b40098012001403b8015001204dc009c003002a382c01a808e8023054c147400f829603ea006c047002500160b680038072000c04180231c79000e00a8043000a000a004c04b037d000e00a8157026d000600180b5002a00dc0008003011a0e1c1c18009040a05dc022809d00ca428c12883530cfa03b40a24009802a00dc0008003011a0e1c0bb8045013a0194034802680070e1c00080370006021c00484891bad00260008037000600440438007004a010c0a78008800f055c0124003802a000401b838706e6003400190a3008a39bc04580068007000c12882410242003c24481cc801f005400183870482094409080370002001c007809d00ca022a007c041007e071a006c0150055000e00a800d00060e1c0284003801a000401b808700220e1c00c81570006003c1be801a801f005401b8001001a0e1c00c800f010e00742198e9902ea163c2448015006630946af8c4f1aee02ac016401d802a00340008037010e11fc1c3801902ae00440018df501820dcc0b88151026603a4019867d03ae07440c44019802a039a006c001006e003400c80870912000401b806d01d2)) (q (ReplayFast.packedGroup 2 0x58c0a58003006603a400385ef015d001e0b1800701ad000e00180390286004c12a81f1000a03141f7879d01ba062c08b84ff0052073404383950bde19ec340807d17ea30a404d8101026a08fc05880bd180a0d2c19b817a8023005c008400f80060054089802a8003000c000400980060024000c1130001) (ReplayFast.packedGroup 1 0x720004006801500350006000800b00ee00540078009000a004c12a812b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23360 : (runProg 6 (evenMask 217) (s23360,get4 s23360 0) p23360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h78 h80 h84 h102 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3999,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5246,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1628,(R (R Z6772 u44 44) u108 108),Z1628,Z1628⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z164 u20 20),Z4379,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1107,Z5602,Z1107,Z1107⟩,⟨(R u102 Z1954 102),(R (R Z7231 u44 44) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 Z367 16),Z4687,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1281 93),(R (R Z6003 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),Z7626,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3351⟩,⟨⟨Z547,(R (R Z4894 u56 56) u120 120),Z547,Z547⟩,⟨(R u84 Z1456 84),Z6448,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2515 113),(R (R Z7826 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),Z5420,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6863 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1144,(R (R Z5689 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1996 39),(R (R Z7336 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3169⟩,⟨⟨(R Z401 u80 80),Z4739,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1343,Z6084,Z1343,Z1343⟩,⟨(R u109 Z2322 109),(R (R Z7669 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨Z568,(R (R Z4962 u56 56) u120 120),Z568,Z568⟩,⟨(R u93 Z1493 93),Z6537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4107 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),(R (R Z5495 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1814 u103 103),(R (R Z6985 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u78 Z290 78),Z4510,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1172,Z5745,Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z7500,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3237⟩,⟨⟨Z489,Z4801,Z489,Z489⟩,⟨Z1383,Z6220,Z1383,Z1383⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7729,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3536⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5002,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6588,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u49 Z2586 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4232,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1040 84),(R (R Z5547 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1847,(R (R Z7111 u44 44) u108 108),Z1847,Z1847⟩,(R u124 Z3026 124)⟩,⟨⟨Z347,Z4568,Z347,Z347⟩,⟨(R Z1222 u20 20),(R (R Z5864 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7567,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3294⟩,⟨⟨Z519,Z4838,Z519,Z519⟩,⟨(R (R Z1438 u20 20) u60 60),Z6380,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R Z7779 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,Z3585⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5047 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z6660,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z905 u20 20),(R (R Z5264 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1654,Z6809,Z1654,Z1654⟩,(R u102 Z2777 102)⟩,⟨⟨Z172,(R (R Z4407 u56 56) u120 120),Z172,Z172⟩,⟨Z1117,(R (R Z5613 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u102 Z1963 102),(R (R Z7272 u44 44) u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 Z373 16),Z4703,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1304,Z6016,Z1304,Z1304⟩,⟨(R Z2240 u108 108),Z7639,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3359⟩,⟨⟨Z555,Z4903,Z555,Z555⟩,⟨(R u29 Z1473 29),Z6460,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2519 113),Z7845,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4067,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z971 84),Z5438,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1736,(R (R Z6867 u44 44) u108 108),Z1736,Z1736⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5701,Z1148,Z1148⟩,⟨(R u39 Z2003 39),Z7349,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3182⟩,⟨⟨(R u1 Z408 1),Z4746,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z6116,Z1354,Z1354⟩,⟨(R u45 Z2330 45),Z7681,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨(R u16 Z576 16),Z4973,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1500,(R (R Z6544 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2552 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1028 84),(R (R Z5505 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1819,(R (R Z7009 u44 44) u108 108),Z1819,Z1819⟩,(R u124 Z2985 124)⟩,⟨⟨Z308,Z4527,Z308,Z308⟩,⟨Z1184,Z5752,Z1184,Z1184⟩,⟨Z2136,(R (R Z7515 u44 44) u108 108),Z2136,Z2136⟩,Z3259⟩,⟨⟨(R u78 Z497 78),Z4813,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1407,Z6256,Z1407,Z1407⟩,⟨(R u109 Z2412 109),(R (R Z7748 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3546⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z5010,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z6604 u44 44) u108 108),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u49 Z2591 49),Z3850⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4239 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z7124,Z1854,Z1854⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z351 u103 103),Z4587,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5938,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2189,(R (R Z7581 u44 44) u108 108),Z2189,Z2189⟩,(R u124 Z3302 124)⟩,⟨⟨Z530,Z4847,Z530,Z530⟩,⟨(R u124 Z1443 124),Z6396,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2496 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3594⟩,⟨⟨(R u16 Z784 16),Z5056,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z6680,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),Z5296,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1658 u80 80),Z6828,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2787⟩,⟨⟨(R u84 Z181 84),Z4427,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1131,(R (R Z5648 u56 56) u120 120),Z1131,Z1131⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7277 u44 44) u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3105⟩,⟨⟨Z385,(R (R Z4716 u56 56) u120 120),Z385,Z385⟩,⟨Z1319,Z6036,Z1319,Z1319⟩,⟨(R u45 Z2301 45),(R (R Z7645 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3384⟩,⟨⟨Z560,Z4932,Z560,Z560⟩,⟨(R u29 Z1483 29),Z6489,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2523 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4075,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R Z5450 u56 56) u120 120),Z988,Z988⟩,⟨(R u102 Z1756 102),(R (R Z6894 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z270 u38 38),Z4494,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1154,(R (R Z5713 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 Z2039 39),(R (R Z7370 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u65 Z446 65),Z4770,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z6140,Z1359,Z1359⟩,⟨(R u45 Z2383 45),(R (R Z7698 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩,⟨⟨Z593,Z4980,Z593,Z593⟩,⟨(R u29 Z1505 29),Z6560,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1032 84),Z5525,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1825,(R (R Z7020 u44 44) u108 108),Z1825,Z1825⟩,Z2997⟩,⟨⟨Z321,(R (R Z4538 u56 56) u120 120),Z321,Z321⟩,⟨Z1196,(R (R Z5785 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2157 u44 44),(R (R Z7539 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3264⟩,⟨⟨(R u78 Z502 78),(R (R Z4822 u56 56) u120 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1411,Z6276,Z1411,Z1411⟩,⟨Z2435,(R (R Z7752 u44 44) u108 108),Z2435,Z2435⟩,Z3566⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R Z6636 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4251,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R (R Z7145 u44 44) u108 108),Z1867,Z1867⟩,Z3038⟩,⟨⟨(R u16 Z355 16),(R (R Z4658 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u84 Z1233 84),Z5976,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2211 u44 44),Z7604,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z537,Z4857,Z537,Z537⟩,⟨(R u84 Z1447 84),Z6416,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2507 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨(R u16 Z794 16),Z5221,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1594 93),Z6700,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2682 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4035 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5308 u56 56) u120 120),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2828⟩,⟨⟨(R u84 Z186 84),Z4451,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1137,Z5662,Z1137,Z1137⟩,⟨(R u39 Z1983 39),Z7323,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z392,Z4731,Z392,Z392⟩,⟨Z1327,Z6064,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R Z7660 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3427⟩,⟨⟨Z564,Z4954,Z564,Z564⟩,⟨(R u93 Z1488 93),Z6520,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2527 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),Z5459,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,(R (R Z6964 u44 44) u108 108),Z1789,Z1789⟩,Z2965⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R (R Z4499 u56 56) u120 120),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1167,Z5737,Z1167,Z1167⟩,⟨(R u102 Z2071 102),(R (R Z7380 u44 44) u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3232⟩,⟨⟨Z475,Z4782,Z475,Z475⟩,⟨Z1370,Z6168,Z1370,Z1370⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7714 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3506⟩,⟨⟨(R Z612 u80 80),Z4991,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6573 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2576 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1036 84),Z5535,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,Z7035,Z1834,Z1834⟩,Z3016⟩,⟨⟨Z332,Z4548,Z332,Z332⟩,⟨Z1203,(R (R Z5849 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2161,(R (R Z7549 u44 44) u108 108),Z2161,Z2161⟩,Z3280⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨Z1419,Z6356,Z1419,Z1419⟩,⟨(R (R Z2482 u108 108) u110 110),Z7771,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3577⟩,⟨⟨Z768,Z5042,Z768,Z768⟩,⟨(R u29 Z1566 29),(R (R Z6648 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2616 113),Z3874⟩⟩,⟨⟨⟨Z150,Z4343,Z150,Z150⟩,⟨Z1095,Z5588,Z1095,Z1095⟩,⟨Z1871,(R (R Z7156 u44 44) u108 108),Z1871,Z1871⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 Z361 16),Z4671,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1244 84),Z5992,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2230,(R (R Z7614 u44 44) u108 108),Z2230,Z2230⟩,Z3325⟩,⟨⟨Z543,Z4884,Z543,Z543⟩,⟨(R u124 Z1452 124),Z6436,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2511 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),(R (R Z6741 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2720 113),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1637,Z6775,Z1637,Z1637⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨(R Z165 u20 20),Z4395,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1108,(R (R Z5604 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u102 Z1956 102),(R (R Z7241 u44 44) u108 108),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 Z370 16),(R (R Z4694 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1286 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),Z7631,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3352⟩,⟨⟨Z548,Z4897,Z548,Z548⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6449,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2516 113),(R (R Z7828 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4055,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),Z5426,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6864 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u65 Z221 65),Z4463,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R (R Z5694 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u39 Z1998 39),Z7341,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3179⟩,⟨⟨(R Z403 u80 80),Z4740,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1348,Z6088,Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R (R Z7670 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨(R u16 Z570 16),Z4964,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1495 93),Z6539,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2532 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4108 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1025 84),(R (R Z5499 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1815,(R (R Z6994 u44 44) u108 108),Z1815,Z1815⟩,(R u124 Z2976 124)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4511,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1173,Z5746,Z1173,Z1173⟩,⟨(R u109 Z2116 109),Z7501,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3242⟩,⟨⟨(R u78 Z491 78),Z4802,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1394,Z6228,Z1394,Z1394⟩,⟨(R u45 Z2398 45),(R (R Z7734 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3538⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5005,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z6596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4234,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1041 84),Z5567,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1848,Z7114,Z1848,Z1848⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z4574 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5865 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R Z7571 u44 44) u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,(R u124 Z3296 124)⟩,⟨⟨Z522,Z4839,Z522,Z522⟩,⟨(R (R Z1439 u20 20) u60 60),Z6384,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u49 Z2490 49),(R (R Z7780 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3587⟩,⟨⟨(R Z776 u77 77),Z5050,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1581 93),Z6664,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2651 u20 20) u56 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z906 u20 20),Z5267,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z6811 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2778⟩,⟨⟨(R u84 Z173 84),(R (R Z4408 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1119,(R (R Z5634 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u102 Z1966 102),(R (R Z7273 u44 44) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z376,Z4706,Z376,Z376⟩,⟨Z1307,Z6020,Z1307,Z1307⟩,⟨Z2241,Z7640,Z2241,Z2241⟩,Z3373⟩,⟨⟨Z556,Z4923,Z556,Z556⟩,⟨(R u29 Z1474 29),Z6464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2520 113),Z3712⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,⟨(R u84 Z972 84),(R (R Z5439 u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1737 u38 38),(R (R Z6868 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u65 Z233 65),Z4487,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,(R (R Z5703 u56 56) u120 120),Z1149,Z1149⟩,⟨Z2030,(R (R Z7355 u44 44) u108 108),Z2030,Z2030⟩,Z3183⟩,⟨⟨(R u65 Z434 65),(R (R Z4747 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z6120,Z1355,Z1355⟩,⟨(R u45 Z2332 45),Z7684,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3493⟩,⟨⟨(R u16 Z577 16),Z4974,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1501 29),Z6548,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1029 84),Z5516,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1821,(R (R Z7016 u44 44) u108 108),Z1821,Z1821⟩,(R u124 Z2986 124)⟩,⟨⟨(R u39 Z309 39),Z4534,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1190,(R (R Z5770 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2144,(R (R Z7524 u44 44) u108 108),Z2144,Z2144⟩,Z3260⟩,⟨⟨(R u78 Z498 78),Z4814,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,Z6260,Z1408,Z1408⟩,⟨(R u109 Z2420 109),(R (R Z7749 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3547⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z5011,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1553,Z6608,Z1553,Z1553⟩,(R u113 Z2602 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4240 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z5576,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,(R (R Z7130 u44 44) u108 108),Z1860,Z1860⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z352 u103 103),Z4588,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1228 84),Z5960,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2203,(R (R Z7590 u44 44) u108 108),Z2203,Z2203⟩,(R u124 Z3303 124)⟩,⟨⟨Z531,Z4852,Z531,Z531⟩,⟨(R u84 Z1444 84),Z6397,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2499 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3595⟩,⟨⟨(R u16 Z785 16),Z5208,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1591 93),Z6688,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u84 Z2663 84) 124),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z923 84),Z5297,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1659,(R (R Z6832 u44 44) u108 108),Z1659,Z1659⟩,(R u39 Z2801 39)⟩,⟨⟨Z182,Z4428,Z182,Z182⟩,⟨Z1133,(R (R Z5649 u56 56) u120 120),Z1133,Z1133⟩,⟨(R (R u102 Z1974 102) u110 110),Z7291,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z386,(R (R Z4718 u56 56) u120 120),Z386,Z386⟩,⟨Z1321,Z6048,Z1321,Z1321⟩,⟨(R u45 Z2302 45),Z7651,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3385⟩,⟨⟨Z561,(R (R Z4933 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1484 93),Z6496,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2524 49),Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),Z5452,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1762,(R (R Z6925 u44 44) u108 108),Z1762,Z1762⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4495,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1155,Z5716,Z1155,Z1155⟩,⟨Z2048,(R (R Z7377 u44 44) u108 108),Z2048,Z2048⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z6144 u44 44) u108 108),Z1360,Z1360⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7705 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3501⟩,⟨⟨Z594,Z4985,Z594,Z594⟩,⟨(R u29 Z1507 29),Z6564,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2557 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1033 84),Z5527,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,(R (R Z7021 u44 44) u108 108),Z1828,Z1828⟩,Z2999⟩,⟨⟨Z328,(R (R Z4539 u56 56) u120 120),Z328,Z328⟩,⟨Z1198,Z5788,Z1198,Z1198⟩,⟨(R Z2158 u44 44),(R (R Z7546 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3267⟩,⟨⟨(R u78 Z503 78),Z4824,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,Z6280,Z1413,Z1413⟩,⟨(R u16 Z2455 16),(R (R Z7753 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3568⟩,⟨⟨(R u16 Z729 16),(R (R Z5038 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1557 29),(R (R Z6640 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2613 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),(R (R Z7152 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3051⟩,⟨⟨Z356,(R (R Z4659 u56 56) u120 120),Z356,Z356⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R (R Z7605 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3318⟩,⟨⟨Z539,Z4858,Z539,Z539⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6420,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u113 Z2508 113),(R (R Z7802 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R u16 Z795 16),Z5224,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1595 93),Z6704,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2708 113),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4036 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R Z5309 u56 56) u120 120),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6849 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2831⟩,⟨⟨(R u84 Z187 84),(R (R Z4454 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1140,(R (R Z5668 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R (R Z7325 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z395,Z4734,Z395,Z395⟩,⟨Z1329,Z6068,Z1329,Z1329⟩,⟨(R u109 Z2318 109),Z7663,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3460⟩,⟨⟨Z565,Z4955,Z565,Z565⟩,⟨(R u93 Z1489 93),Z6528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2528 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),(R (R Z5460 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1799,Z6971,Z1799,Z1799⟩,(R Z2968 u60 60)⟩,⟨⟨(R u78 Z284 78),(R (R Z4500 u56 56) u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1169,(R (R Z5739 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2074,(R (R Z7381 u44 44) u108 108),Z2074,Z2074⟩,Z3233⟩,⟨⟨(R Z480 u14 14),Z4783,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1375,Z6184,Z1375,Z1375⟩,⟨(R u45 Z2394 45),(R (R Z7716 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3527⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4997,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z6576 u44 44) u108 108),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u49 Z2577 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1037 84),Z5537,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,(R (R Z7061 u44 44) u108 108),Z1837,Z1837⟩,Z3018⟩,⟨⟨Z334,Z4550,Z334,Z334⟩,⟨Z1204,(R (R Z5853 u56 56) u120 120),Z1204,Z1204⟩,⟨(R Z2162 u44 44),(R (R Z7550 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z3290 u56 56) u60 60)⟩,⟨⟨Z513,Z4833,Z513,Z513⟩,⟨Z1425,Z6364,Z1425,Z1425⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R Z7776 u44 44) u108 108),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,Z3578⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5043 u56 56) u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6649 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),Z3875⟩⟩,⟨⟨⟨Z156,(R (R Z4354 u56 56) u120 120),Z156,Z156⟩,⟨Z1096,(R (R Z5594 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7157 u44 44) u108 108),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z3083 124)⟩,⟨⟨Z363,(R (R Z4678 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1251 u120 120),Z5996,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2232,(R (R Z7615 u44 44) u108 108),Z2232,Z2232⟩,Z3333⟩,⟨⟨Z544,(R (R Z4885 u56 56) u120 120),Z544,Z544⟩,⟨(R u84 Z1453 84),Z6440,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2512 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5236,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,(R (R Z6757 u44 44) u108 108),Z1624,Z1624⟩,Z2734,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4003,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z900,Z5257,Z900,Z900⟩,⟨Z1650,(R (R Z6799 u44 44) u108 108),Z1650,Z1650⟩,(R u102 Z2768 102)⟩,⟨⟨(R Z166 u20 20),Z4402,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1111,Z5606,Z1111,Z1111⟩,⟨(R u102 Z1957 102),(R (R Z7250 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u16 Z371 16),(R (R Z4695 u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1292 93),Z6008,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),(R (R Z7636 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3355⟩,⟨⟨Z550,(R (R Z4899 u56 56) u120 120),Z550,Z550⟩,⟨(R u124 Z1458 124),Z6451,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2517 113),(R (R Z7829 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R (R Z5427 u56 56) u120 120),Z962,Z962⟩,⟨Z1712,(R (R Z6865 u44 44) u108 108),Z1712,Z1712⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u65 Z226 65),Z4466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5698 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1999 39),Z7342,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3180⟩,⟨⟨(R Z404 u80 80),Z4741,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1350,Z6092,Z1350,Z1350⟩,⟨(R u109 Z2325 109),(R (R Z7671 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩,⟨⟨(R u16 Z571 16),Z4967,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1497 93),Z6540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2549 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1026 84),Z5501,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1817 u103 103),(R (R Z7002 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4514,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1177,(R (R Z5748 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u109 Z2122 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3254⟩,⟨⟨(R u78 Z492 78),Z4808,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1396,Z6244,Z1396,Z1396⟩,⟨(R u109 Z2409 109),Z7740,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩,⟨⟨(R u78 Z714 78),Z5007,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6600,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u49 Z2589 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4235,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5568 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1850,Z7117,Z1850,Z1850⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z4575 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5868,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7576,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R u124 Z3297 124)⟩,⟨⟨Z524,Z4844,Z524,Z524⟩,⟨Z1440,Z6388,Z1440,Z1440⟩,⟨(R u49 Z2492 49),(R (R Z7781 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨(R u16 Z782 16),(R (R Z5052 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1582 93),Z6668,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2652 u20 20) u60 60),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z907 u20 20),(R (R Z5273 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1656 u80 80),Z6817,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u102 Z2780 102)⟩,⟨⟨(R u84 Z175 84),Z4419,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1122,(R (R Z5639 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u102 Z1969 102),(R (R Z7274 u44 44) u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z380,(R (R Z4714 u56 56) u120 120),Z380,Z380⟩,⟨Z1309,Z6024,Z1309,Z1309⟩,⟨(R u45 Z2298 45),Z7641,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3375⟩,⟨⟨Z557,Z4924,Z557,Z557⟩,⟨(R u29 Z1475 29),(R (R Z6468 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2521 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z5441,Z979,Z979⟩,⟨(R u102 Z1749 102),Z6877,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z244 u77 77),Z4488,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1152,(R (R Z5704 u56 56) u120 120),Z1152,Z1152⟩,⟨(R u39 Z2035 39),(R (R Z7363 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3206⟩,⟨⟨(R u65 Z440 65),Z4750,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z6132,Z1356,Z1356⟩,⟨(R u45 Z2335 45),Z7687,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3495⟩,⟨⟨Z579,(R (R Z4975 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1502 29),Z6552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4198,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),(R (R Z5517 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1822,(R (R Z7017 u44 44) u108 108),Z1822,Z1822⟩,(R u124 Z2987 124)⟩,⟨⟨(R u39 Z310 39),Z4535,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1193,(R (R Z5779 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2153,Z7530,Z2153,Z2153⟩,Z3261⟩,⟨⟨Z500,Z4815,Z500,Z500⟩,⟨Z1409,(R (R Z6268 u44 44) u108 108),Z1409,Z1409⟩,⟨(R u109 Z2421 109),(R (R Z7750 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3563⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z5015,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1554 29),Z6612,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z7136,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3034 124)⟩,⟨⟨Z353,Z4651,Z353,Z353⟩,⟨Z1229,Z5964,Z1229,Z1229⟩,⟨Z2209,Z7596,Z2209,Z2209⟩,Z3306⟩,⟨⟨Z535,Z4854,Z535,Z535⟩,⟨Z1445,Z6400,Z1445,Z1445⟩,⟨(R u49 Z2505 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩,⟨⟨(R u16 Z786 16),Z5209,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1592 93),Z6692,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 (R u84 Z2669 84) 124),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z924 84),(R (R Z5299 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6835,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2805⟩,⟨⟨(R u84 Z184 84),Z4430,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1134,Z5652,Z1134,Z1134⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7313 u44 44) u108 108),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z389,(R (R Z4719 u56 56) u120 120),Z389,Z389⟩,⟨Z1322,Z6052,Z1322,Z1322⟩,⟨(R u45 Z2305 45),(R (R Z7653 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3395⟩,⟨⟨Z562,Z4935,Z562,Z562⟩,⟨(R u93 Z1485 93),Z6500,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2525 49),Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5454,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R (R Z6952 u44 44) u108 108),Z1765,Z1765⟩,Z2946⟩,⟨⟨(R u78 Z275 78),(R (R Z4497 u56 56) u120 120),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1158,(R (R Z5734 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u102 Z2067 102),(R (R Z7378 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3211⟩,⟨⟨(R Z455 u77 77),Z4779,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1368,Z6148,Z1368,Z1368⟩,⟨(R u45 Z2385 45),(R (R Z7712 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3503⟩,⟨⟨Z599,(R (R Z4987 u56 56) u120 120),Z599,Z599⟩,⟨(R u29 Z1509 29),Z6568,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2558 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4207,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1034 84),(R (R Z5528 u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1830,Z7030,Z1830,Z1830⟩,Z3011⟩,⟨⟨Z329,(R (R Z4540 u56 56) u120 120),Z329,Z329⟩,⟨Z1200,(R (R Z5839 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2159 u44 44),(R (R Z7547 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3268⟩,⟨⟨(R u78 Z504 78),Z4826,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1414,Z6288,Z1414,Z1414⟩,⟨(R Z2456 u44 44),Z7767,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3572⟩,⟨⟨Z750,Z5040,Z750,Z750⟩,⟨(R u29 Z1564 29),(R (R Z6641 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4315,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5586,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),(R (R Z7153 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u16 Z358 16),(R (R Z4660 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1238 84),Z5984,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2215,(R (R Z7612 u44 44) u108 108),Z2215,Z2215⟩,Z3319⟩,⟨⟨Z541,(R (R Z4864 u56 56) u120 120),Z541,Z541⟩,⟨(R u124 Z1449 124),(R (R Z6424 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2509 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨(R u16 Z796 16),Z5229,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,(R (R Z6724 u44 44) u108 108),Z1604,Z1604⟩,(R u113 Z2714 113),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),Z5312,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6856 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z189,(R (R Z4455 u56 56) u120 120),Z189,Z189⟩,⟨Z1142,Z5670,Z1142,Z1142⟩,⟨(R u39 Z1987 39),Z7331,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z398,Z4737,Z398,Z398⟩,⟨Z1330,(R (R Z6076 u44 44) u108 108),Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R (R Z7667 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩,⟨⟨(R u16 Z566 16),Z4959,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1490 93),Z6529,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R (R Z5469 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1812 u103 103),(R (R Z6975 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u78 Z287 78),Z4506,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1170,Z5741,Z1170,Z1170⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7382 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3234⟩,⟨⟨(R u78 Z486 78),Z4799,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1380,(R (R Z6208 u44 44) u108 108),Z1380,Z1380⟩,⟨(R u45 Z2395 45),(R (R Z7717 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4998 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z6580,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2578 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4227,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1038 84),(R (R Z5538 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1840 u44 44),(R (R Z7088 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z3021 u60 60)⟩,⟨⟨Z340,Z4551,Z340,Z340⟩,⟨Z1209,(R (R Z5858 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2171,(R (R Z7551 u44 44) u108 108),Z2171,Z2171⟩,(R u124 Z3291 124)⟩,⟨⟨Z515,(R (R Z4834 u56 56) u120 120),Z515,Z515⟩,⟨(R (R Z1435 u20 20) u60 60),Z6368,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R Z7777 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,Z3581⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5045,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z6652 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2626,Z3876⟩⟩,⟨⟨⟨Z159,(R (R Z4356 u56 56) u120 120),Z159,Z159⟩,⟨Z1099,Z5596,Z1099,Z1099⟩,⟨(R u109 (R u102 Z1906 102) 109),Z7167,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z4679 u56 56) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,Z6000,Z1254,Z1254⟩,⟨Z2234,(R (R Z7616 u44 44) u108 108),Z2234,Z2234⟩,Z3335⟩,⟨⟨Z545,Z4887,Z545,Z545⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6444,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u113 Z2513 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1625 16),Z6766,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2743,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z5263,Z901,Z901⟩,⟨(R Z1653 u80 80),Z6805,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2769⟩,⟨⟨(R Z167 u20 20),(R (R Z4406 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1114,Z5607,Z1114,Z1114⟩,⟨(R u102 Z1962 102),(R (R Z7258 u44 44) u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 Z3096 124)⟩,⟨⟨Z372,(R (R Z4696 u56 56) u120 120),Z372,Z372⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2239 u108 108),Z7638,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3357⟩,⟨⟨Z551,(R (R Z4900 u56 56) u120 120),Z551,Z551⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6456,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2518 113),(R (R Z7831 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z967 84),Z5432,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1735 u38 38),(R (R Z6866 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u65 Z227 65),Z4471,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z5700,Z1147,Z1147⟩,⟨(R u39 Z2001 39),(R (R Z7346 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3181⟩,⟨⟨(R Z405 u80 80),Z4744,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1353,Z6096,Z1353,Z1353⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z7672 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3489⟩,⟨⟨Z573,Z4972,Z573,Z573⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6541 u44 44) u108 108),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2551 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1027 84),Z5502,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1818,Z7008,Z1818,Z1818⟩,(R u124 Z2984 124)⟩,⟨⟨Z300,Z4516,Z300,Z300⟩,⟨Z1180,(R (R Z5749 u56 56) u120 120),Z1180,Z1180⟩,⟨Z2133,Z7511,Z2133,Z2133⟩,Z3258⟩,⟨⟨(R u78 Z496 78),(R (R Z4809 u56 56) u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1402,Z6248,Z1402,Z1402⟩,⟨(R u109 Z2411 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3545⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5008 u56 56) u120 120),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z6601 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2590 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4238 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5571,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,(R (R Z7121 u44 44) u108 108),Z1851,Z1851⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z4576 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5871 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7577,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3300⟩,⟨⟨Z529,(R (R Z4845 u56 56) u120 120),Z529,Z529⟩,⟨Z1442,Z6392,Z1442,Z1442⟩,⟨(R u49 Z2494 49),Z7793,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩,⟨⟨(R u16 Z783 16),(R (R Z5053 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),Z6676,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4027,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z920 84),(R (R Z5294 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1657 u80 80),(R (R Z6822 u44 44) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2782 u120 120)⟩,⟨⟨Z176,Z4422,Z176,Z176⟩,⟨Z1124,(R (R Z5643 u56 56) u120 120),Z1124,Z1124⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z7275 u44 44) u108 108),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z382,(R (R Z4715 u56 56) u120 120),Z382,Z382⟩,⟨Z1311,Z6028,Z1311,Z1311⟩,⟨(R u45 Z2299 45),Z7642,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3378⟩,⟨⟨Z559,Z4926,Z559,Z559⟩,⟨(R u29 Z1477 29),Z6476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2522,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5449,Z980,Z980⟩,⟨(R u102 Z1751 102),Z6882,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨Z1153,Z5712,Z1153,Z1153⟩,⟨(R u39 Z2037 39),Z7369,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z6136,Z1357,Z1357⟩,⟨Z2382,(R (R Z7690 u44 44) u108 108),Z2382,Z2382⟩,Z3498⟩,⟨⟨(R u16 Z582 16),Z4977,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),Z6556,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2555 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),Z5522,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,(R (R Z7018 u44 44) u108 108),Z1824,Z1824⟩,(R u124 Z2988 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z4537 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1195,(R (R Z5784 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2156,(R (R Z7532 u44 44) u108 108),Z2156,Z2156⟩,Z3263⟩,⟨⟨Z501,Z4821,Z501,Z501⟩,⟨Z1410,Z6272,Z1410,Z1410⟩,⟨(R u109 Z2424 109),(R (R Z7751 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3564⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z5017 u56 56) u120 120),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1555 29),(R (R Z6632 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5580,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),(R (R Z7138 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨Z354,Z4655,Z354,Z354⟩,⟨(R u84 Z1232 84),Z5968,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2210 u44 44),(R (R Z7598 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3309 124)⟩,⟨⟨Z536,(R (R Z4855 u56 56) u120 120),Z536,Z536⟩,⟨(R u124 Z1446 124),Z6412,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2506 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R u16 Z787 16),(R (R Z5218 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),Z6696,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 (R u84 Z2674 84) 124),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z925 84),(R (R Z5303 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6841 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u39 Z2807 39)⟩,⟨⟨Z185,Z4450,Z185,Z185⟩,⟨Z1135,(R (R Z5659 u56 56) u120 120),Z1135,Z1135⟩,⟨(R (R u102 Z1976 102) u110 110),Z7320,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z391,(R (R Z4720 u56 56) u120 120),Z391,Z391⟩,⟨Z1323,Z6056,Z1323,Z1323⟩,⟨(R u45 Z2306 45),Z7659,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3417⟩,⟨⟨Z563,Z4936,Z563,Z563⟩,⟨(R u93 Z1486 93),(R (R Z6508 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2526 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z5457,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u39 Z1770 39),Z6958,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2956⟩,⟨⟨(R u78 Z281 78),(R (R Z4498 u56 56) u120 120),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1161,Z5736,Z1161,Z1161⟩,⟨(R u102 Z2069 102),(R (R Z7379 u44 44) u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3216⟩,⟨⟨Z459,(R (R Z4780 u56 56) u120 120),Z459,Z459⟩,⟨Z1369,Z6156,Z1369,Z1369⟩,⟨(R u45 Z2386 45),(R (R Z7713 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨Z605,Z4990,Z605,Z605⟩,⟨(R u93 Z1527 93),Z6572,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2575,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1035 84),Z5530,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z7033,Z1831,Z1831⟩,Z3012⟩,⟨⟨Z331,Z4547,Z331,Z331⟩,⟨Z1201,(R (R Z5843 u56 56) u120 120),Z1201,Z1201⟩,⟨(R Z2160 u44 44),(R (R Z7548 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3274⟩,⟨⟨Z509,Z4827,Z509,Z509⟩,⟨Z1416,Z6352,Z1416,Z1416⟩,⟨Z2469,(R (R Z7769 u44 44) u108 108),Z2469,Z2469⟩,Z3575⟩,⟨⟨Z767,Z5041,Z767,Z767⟩,⟨(R u29 Z1565 29),(R (R Z6644 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),Z3873⟩⟩,⟨⟨⟨Z141,Z4327,Z141,Z141⟩,⟨Z1091,Z5587,Z1091,Z1091⟩,⟨(R Z1870 u108 108),(R (R Z7154 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z359,Z4667,Z359,Z359⟩,⟨(R u84 Z1239 84),Z5988,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2229,(R (R Z7613 u44 44) u108 108),Z2229,Z2229⟩,Z3320⟩,⟨⟨Z542,Z4867,Z542,Z542⟩,⟨(R u84 Z1450 84),Z6428,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2510 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩,⟨⟨(R u16 Z797 16),Z5230,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,Z6730,Z1606,Z1606⟩,(R u113 Z2719 113),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z958 u20 20),Z5418,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6858,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2835 u120 120)⟩,⟨⟨Z194,(R (R Z4456 u56 56) u120 120),Z194,Z194⟩,⟨Z1143,Z5671,Z1143,Z1143⟩,⟨(R u39 Z1989 39),Z7332,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3158⟩,⟨⟨(R Z400 u80 80),Z4738,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,⟨(R u109 Z2320 109),(R (R Z7668 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3463⟩,⟨⟨Z567,Z4961,Z567,Z567⟩,⟨(R u93 Z1492 93),Z6536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2530 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4106 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),Z5489,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1813 u103 103),Z6981,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4507,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1171,(R (R Z5743 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u45 Z2084 45),(R (R Z7494 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3235⟩,⟨⟨Z488,Z4800,Z488,Z488⟩,⟨Z1381,Z6212,Z1381,Z1381⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7726,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3531⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5001,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6584,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4231,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),Z5540,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1845,(R (R Z7100 u44 44) u108 108),Z1845,Z1845⟩,(R Z3023 u60 60)⟩,⟨⟨Z343,Z4563,Z343,Z343⟩,⟨Z1215,(R (R Z5859 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2182,Z7563,Z2182,Z2182⟩,Z3293⟩,⟨⟨Z518,Z4836,Z518,Z518⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6376 u44 44) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7778 u44 44) u108 108),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3582⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5046,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1569 29),Z6656,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2628,Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4362,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1102,Z5597,Z1102,Z1102⟩,⟨(R u102 Z1951 102),Z7227,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 Z3087 124)⟩,⟨⟨Z365,(R (R Z4680 u56 56) u120 120),Z365,Z365⟩,⟨(R u29 Z1255 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R (R Z7617 u44 44) u108 108),Z2235,Z2235⟩,Z3339⟩,⟨⟨Z546,(R (R Z4890 u56 56) u120 120),Z546,Z546⟩,⟨(R u124 Z1455 124),Z6445,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2514 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5245,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1626 16),Z6770,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2752,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23360 ok23360)
