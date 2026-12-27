import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 9371810759746200797200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1630351) (lf 1008906380142968886) (lf 1630351) (lf 1630351)) (node (lf 139104396091621) (lf 134152230699016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950764785684) (lf 98967723868206) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135254830145746) (lf 135250333057032) (lf 135254830145746) (lf 135254830145746)) (node (lf 16175145137) (lf 140749300678670) (lf 16175145137) (lf 16175145137))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1130512369127571492) (lf 1843423) (lf 1843423)) (node (lf 66528440393817) (lf 9076861025044543668262) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 127005875364007) (lf 1144013272338382900) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 8855337967672552390696) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 9076897092324469669996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 1008885489422041104) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974497) (lf 7822338331533634011208) (lf 1974497) (lf 1974497)) (node (lf 1957999) (lf 1099008059235991560) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503480342) (lf 116560312827956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900403601495457864) (lf 738675560569667598) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727329415221) (lf 140753058463764) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 14362001475) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7527028273677414498334) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 1044926383417786406) (lf 942147) (lf 942147)) (node (lf 14020088513050675347548) (lf 140750777352262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11342766245) (lf 963886874261880867) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 1071984265065775208) (lf 62129454227529) (lf 62129454227529)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 123155906297886) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309215443) (lf 9298167936022699835476) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 1044931879969292300) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 1581237) (lf 139650191573046) (lf 1581237) (lf 1581237)) (node (lf 2056413) (lf 11812167700) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 140753058463766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 17046986878) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 864777997927317534) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 127555161251944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 891820484265033796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745468587) (lf 98965710602256) (lf 11745468587) (lf 11745468587)) (node (lf 12101532535098123534404) (lf 864786794020339758) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1080992019110461608) (lf 1130537662861443182) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 3691405331) (lf 11275272232) (lf 3691405331) (lf 3691405331)) (node (lf 120960574963908) (lf 91269867290632) (lf 120960574963908) (lf 120960574963908)) (node (lf 202317723697256) (lf 747675606019391502) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 11879456909) (lf 11275624488) (lf 11879456909) (lf 11879456909)) (node (lf 1548459) (lf 138551887888456) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 11812167702) (lf 6241820749) (lf 6241820749)) (node (lf 113039213253971786519593014) (lf 1107975676206186532) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 6641602578041397330052) (lf 783720904101576748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559281) (lf 7822194198753371848744) (lf 17248559281) (lf 17248559281)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686273) (lf 1153056757825585222) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 97318390292621) (lf 6641602564839673528336) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 7822239241346715402292) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722662989) (lf 108856348950536) (lf 62129722662989) (lf 62129722662989)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 900799098364952592) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 7896107289032050409536) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091565) (lf 107758045659144) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 112161863598126) (lf 16443220149) (lf 16443220149)) (node (lf 53332287348821) (lf 698136016963354636) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679219) (lf 8707908115977032499214) (lf 7852679219) (lf 7852679219))) (node (node (lf 10256777044239291965458) (lf 13423108168) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107757) (lf 131956428636256) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 1693419988264583256) (lf 1044942877501489220) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8486322021408760414342) (lf 1144014371850010678) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377182341) (lf 8265060171711282511912) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 127553751547992) (lf 15638257863) (lf 15638257863)) (node (lf 3457285) (lf 1153056760912593012) (lf 3457285) (lf 3457285)))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 1143993478646005776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079629) (lf 9298113886230101524552) (lf 16175079629) (lf 16175079629)) (node (lf 69826572574767) (lf 140753998102536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891648401546) (lf 3539321) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577454263) (lf 12080578612) (lf 16577454263) (lf 16577454263)) (node (lf 761931) (lf 85221681332238) (lf 761931) (lf 761931)) (node (lf 66528306044981) (lf 140748628738070) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (node (lf 8523341871) (lf 9297915704756752678942) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1130534359494672422) (lf 1990885) (lf 1990885)) (node (lf 114852565098911132447113276) (lf 134152230699096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11879653541) (lf 1144031966183538774) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1130538761970434152) (lf 66528037642313) (lf 66528037642313)) (lf 3408145))) (node (node (node (lf 1006706695) (lf 3178841) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 139648580960286) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 1144031961552978006) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 140749300662284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 516157) (lf 117660629778496) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 10402594836) (lf 2056415) (lf 2056415)) (node (lf 1135041811574325428) (lf 1153012775078117412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29140078370853) (lf 774708756708950046) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 7896161313535881281566) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 130853696135278) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 1062957271447437380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15772016811) (lf 112159850332176) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 7822338317239982850094) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 1130538762775740532) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490079))) (node (node (node (lf 40134925950983) (lf 3228003) (lf 40134925950983) (lf 40134925950983)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 134155184283844) (lf 11812167688) (lf 134155184283844) (lf 134155184283844)) (node (lf 132507192074417) (lf 78071231332366) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 127553751547926) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 9076861023945032040484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 918828892922937388) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7822203205952626606120) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130534361507938372) (lf 16443547813) (lf 16443547813)) (node (lf 1157564759124213952) (lf 1099008059235991640) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 130304007577765) (lf 774698308798349328) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 9298023803242437673012) (lf 13758980237) (lf 13758980237)) (node (lf 62129722466349) (lf 1062939679260966920) (lf 62129722466349) (lf 62129722466349)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 918813496874467344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770662473870) (lf 8855355995265201438784) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 108857557303304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42332338626565) (lf 3441009) (lf 42332338626565) (lf 42332338626565)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 138000521592844) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662515) (lf 1153056754067488782) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 13690830915) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 16107110512) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 96768164585510) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 1107993272284790852) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1008898683561574440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 138004682096728) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 95668115193886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174882961) (lf 9371954905720602493000) (lf 16174882961) (lf 16174882961)) (node (lf 13503521126143666995246) (lf 792723703766220812) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17043571204107) (lf 3391869) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974220161190) (lf 109963377180726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007711) (lf 1130537656418992142) (lf 1007711) (lf 1007711)) (node (lf 112434528969722038816768052) (lf 127555160834070) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843345) (lf 16107724912) (lf 1843345) (lf 1843345)) (node (lf 12953575583) (lf 7379481342685233922078) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 140748629696550) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1108013063494090856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1044931881915957412) (lf 1144037461594194016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 40136939708425) (lf 810743598491795502) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 1130537662727225452) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178773))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1543626759) (lf 1543626759)) (node (lf 8855301943827497320616) (lf 100066832859176) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327403610133) (lf 9372081019704308629600) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 140746884317196) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007677) (lf 138551351017536) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 138004682096660) (lf 1728667) (lf 1728667)) (node (lf 69827109511271) (lf 1044931881579905060) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414891845003001860) (lf 1144003926154002462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 8855446048566051340318) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 135251742646390) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 9076861041537218084932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33538124849165) (lf 131951059927056) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 954858786567913518) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1062926485121237000) (lf 15906726091) (lf 15906726091)) (lf 3260709))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 138001997414408) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347177) (lf 792723703900438542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122323) (lf 12080021539) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466523) (lf 139651667968076) (lf 1466523) (lf 1466523)) (node (lf 1135030266232471756) (lf 135250333057046) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 135805189939383) (lf 1044931881714122790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952419553314) (lf 1144008874291871788) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 9371729708147047514152) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 140753863868504) (lf 3162371) (lf 3162371))) (node (node (lf 130303739076749) (lf 8264925050528321617936) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 8265096207105371308084) (lf 14832738445) (lf 14832738445)) (node (lf 110016824881924623630630956) (lf 1062940778772611080) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 954842293893496848) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679505) (lf 9298167925027583557696) (lf 1679505) (lf 1679505)) (node (lf 8855504637150434525356) (lf 129749620555784) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95117487743115) (lf 3359091) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437260579116744491030) (lf 100067638165556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865737) (lf 1044920335097200652) (lf 66526426865737) (lf 66526426865737)) (node (lf 9224480056519836713138) (lf 17181310996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 14227767363) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 17046683768) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818520) (lf 1130511269750145062) (lf 193520556818520) (lf 193520556818520)) (node (lf 2089211) (lf 1062958375522631750) (lf 2089211) (lf 2089211))) (node (node (lf 1333122667058085924) (lf 1135017070347386952) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12027736542807803314182) (lf 1144006672785539112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 17181139032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 109961766567966) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 9371954907919625748556) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090799) (lf 792724803277864972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750411) (lf 3506557) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953510057) (lf 123157516910646) (lf 12953510057) (lf 12953510057)) (node (lf 104576584825608356753915930) (lf 91269867290644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 140750642249750) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 1597560) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7379508364282998194206) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 108863463579718) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 1108016362028974190) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7181017131) (lf 86871082516496) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 819750797746552878) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 1130538762238869612) (lf 132506789388457) (lf 132506789388457)) (lf 3162391))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 8855301943827363070096) (lf 116559507521576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 102762974726248130400632852) (lf 10402037768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 1153051256375050252) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 1008895936393117712) (lf 9731956877) (lf 9731956877)) (node (lf 1007679) (lf 117661166649416) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 90170355646486) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 1107982276363206692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905692598437) (lf 92367030345768) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581245) (lf 1134993975838441502) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 17181925552) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904033) (lf 1153049061244076102) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11068532857727317475340) (lf 9371657637358869921808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 1008901982096457774) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 129749619998728) (lf 1941613) (lf 1941613)) (lf 3211559))) (node (node (node (lf 9740205152083120300038) (lf 3178861) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 138004279394312) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419347121) (lf 1044931880103510030) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 12215148598) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056347) (lf 14228062292) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 96768030367780) (lf 8523604055) (lf 8523604055)) (node (lf 1112522164304265398) (lf 1062940778773020710) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059377319) (lf 1080971124630487086) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 864783495485456424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 138001997561926) (lf 7986864231) (lf 7986864231)) (node (lf 3227907) (lf 9076861061328427384936) (lf 3227907) (lf 3227907))) (node (node (lf 8707709976289488486540) (lf 7822239221555506102288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663175) (lf 8265006136212335362102) (lf 1663175) (lf 1663175)) (node (lf 132507057873069) (lf 11811880968) (lf 132507057873069) (lf 132507057873069)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 7527172381168909221904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1826959) (lf 9371954895824997842998) (lf 1826959) (lf 1826959)) (node (lf 132507057823949) (lf 135251742343176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3211631) (lf 9597722763) (lf 9597722763)) (node (lf 12148170917) (lf 100067235512366) (lf 12148170917) (lf 12148170917)) (node (lf 135254360342726) (lf 138005219033096) (lf 135254360342726) (lf 135254360342726)) (node (lf 17248952497) (lf 1153029266276384782) (lf 17248952497) (lf 17248952497))) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 14362280022) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 90170356072484) (lf 17114603743) (lf 17114603743)) (node (lf 66528440295513) (lf 1153056755678101542) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6715398561535624495238) (lf 963877534855512118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 900812292504485928) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1153055660864077932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 9371954874934276915216) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843345) (lf 9298077857433082495048) (lf 1843345) (lf 1843345)) (node (lf 69826572574827) (lf 1108015258624950280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835717) (lf 3277175) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388647) (lf 117659824472116) (lf 12282388647) (lf 12282388647)) (node (lf 12691900407449987481672) (lf 1130494775464869902) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 64329148440629) (lf 1108015258624950292) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86441664369572064459407374) (lf 14362894422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 7822176178857304195102) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347516) (lf 127555160834136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879653543) (lf 963886881576763476) (lf 11879653543) (lf 11879653543)) (node (lf 118210990497927) (lf 9297969755648862617644) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500738633) (lf 1099005862830047336) (lf 66527500738633) (lf 66527500738633)) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849681) (lf 131951999451166) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1080980466855444564) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 1062946278478807052) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 1482921) (lf 109964048269376) (lf 1482921) (lf 1482921)) (node (lf 1810587) (lf 16845766676) (lf 1810587) (lf 1810587)) (node (lf 1135041812513849524) (lf 1108015258624950294) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 7822320294045380313118) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 138004279984232) (lf 1876069) (lf 1876069)) (node (lf 141304358953199) (lf 8560181070686570725444) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11611234443) (lf 100065222246416) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098123534344) (lf 9298023799943902789678) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855486620552901755048) (lf 1108016360619688046) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408159))) (node (node (node (lf 108862792384647) (lf 3539297) (lf 108862792384647) (lf 108862792384647)) (node (lf 7717969971) (lf 138549740404776) (lf 7717969971) (lf 7717969971)) (node (lf 134155184283858) (lf 137999849668616) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192107241) (lf 96766552883214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187981) (lf 13087604776) (lf 1187981) (lf 1187981)) (node (lf 1548443) (lf 139651399532616) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 107762541953046) (lf 8389369941) (lf 8389369941)) (node (lf 113038991888536552793096246) (lf 140748494929956) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526040113757855906) (lf 878297596391964716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 774711502937882664) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933)) (node (lf 141304224555201) (lf 1062977062656868440) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 130304007577771) (lf 7527046280379342618640) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601153036) (lf 9297978767246163886132) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662957) (lf 129749620015112) (lf 62129722662957) (lf 62129722662957)) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 11142112669538808283150) (lf 9371846788543219826704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681615) (lf 900825486644019264) (lf 16040681615) (lf 16040681615)) (node (lf 132507057627309) (lf 1044942872669356040) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 24740152582155) (lf 3342703) (lf 24740152582155) (lf 24740152582155)) (node (lf 16443154597) (lf 116559910174766) (lf 16443154597) (lf 16443154597)) (node (lf 48934106603593) (lf 85221546557452) (lf 48934106603593) (lf 48934106603593)) (node (lf 111830139851395719213236274) (lf 1153049057485979662) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10256777044238822162438) (lf 13422362691) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 15033368672) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 140748495478820) (lf 2089183) (lf 2089183)) (node (lf 1693419988264484952) (lf 1062957276011003972) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8486322024707295297670) (lf 1144021519950659638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 918826691014000680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 138004279394392) (lf 15638257831) (lf 15638257831)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 9372080975723843518480) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174915729) (lf 9298122893429356281928) (lf 16174915729) (lf 16174915729)) (node (lf 69826438324271) (lf 1152999579327774732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577388711) (lf 138550545711156) (lf 16577388711) (lf 16577388711)) (node (lf 1007709) (lf 1044920335231418382) (lf 1007709) (lf 1007709)) (node (lf 66528305913909) (lf 107763951239190) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1581215) (lf 15033983072) (lf 1581215) (lf 1581215)) (node (lf 8523341855) (lf 9371702681051725103134) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1098969578946330662) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 135251742343256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104984289445) (lf 123153356161059) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 1008900882584829996) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 140753058881640) (lf 66528037642281) (lf 66528037642281)) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3211609) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607917) (lf 94569274638376) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 1080987063925211232) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 882782498684698636) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745353871) (lf 10939924496) (lf 11745353871) (lf 11745353871)) (node (lf 499763) (lf 123158187999296) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 127553751547924) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 882802294994272292) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338053) (lf 819744752982736926) (lf 29140078338053) (lf 29140078338053)) (node (lf 21475369022) (lf 954849990474891294) (lf 21475369022) (lf 21475369022)) (node (lf 7047258149) (lf 138004682637422) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106302) (lf 140750642413636) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8633859947400709554314) (lf 116557896908816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 7896125293534955274286) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 140754334679156) (lf 7449976939) (lf 7449976939)) (lf 3178789))) (node (node (node (lf 22541129293829) (lf 3309923) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 16845766664) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 1044913185855029262) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 131955086458956) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 138004279394326) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 882802295128490022) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724216359) (lf 918841537910636588) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 8855220874082240544808) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1098986071620747332) (lf 15369543845) (lf 15369543845)) (node (lf 9482770506746634698944) (lf 1108015258624950360) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 103915728511117) (lf 9297933711458680799248) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 7822320306140008218676) (lf 15906480325) (lf 15906480325)) (node (lf 68726792429645) (lf 140748494503944) (lf 68726792429645) (lf 68726792429645)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 9298077826646756917264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679561) (lf 918839885153534016) (lf 1679561) (lf 1679561)) (node (lf 139104127393965) (lf 1044943972181000200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 11677925422) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 882790748511567884) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880275) (lf 96768029392916) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 13691805772) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 138554572243056) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 96768164323366) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1007731) (lf 140750643134532) (lf 1007731) (lf 1007731))) (node (node (lf 57727112241161) (lf 963880282359513160) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 9371954888128416448552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 134150821412952) (lf 16577781959) (lf 16577781959)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 98966650126366) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069563076752) (lf 1135017065582624840) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13503584176538450182190) (lf 738667310608580620) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (node (lf 12953510069) (lf 112162400469046) (lf 12953510069) (lf 12953510069)) (node (lf 778267) (lf 1130538755930636302) (lf 778267) (lf 778267)) (node (lf 139104664576213) (lf 130853695766550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843393) (lf 983075) (lf 1843393) (lf 1843393)) (node (lf 17114341567) (lf 7895990176750040891422) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 140754334040102) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 140753059053672) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 7084369475098456277038) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 1108015258624950299) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 8855234388183685070992) (lf 105564391079976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135043605) (lf 1135039055815180400) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 8707908114877520871436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 149534722342924) (lf 774708755769425936) (lf 149534722342924) (lf 149534722342924)) (node (lf 516147) (lf 139650862661696) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 134150821412884) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 1062946280089419812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274414894044026257412) (lf 774711505823563816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575601) (lf 1008893186003435550) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 138005219508342) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002353) (lf 1153051260133146692) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 59926403915789) (lf 9664659472) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8265105211006091182126) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 140746883694600) (lf 16040943819) (lf 16040943819)) (lf 3309861))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 116559775957036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 10402594824) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 792724803412082702) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801122309) (lf 12080930868) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056371) (lf 117661971955796) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 17181138966) (lf 6510338135) (lf 6510338135)) (node (lf 1144050111280365782) (lf 1098975077242667046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811084653856798556166) (lf 864786796906020910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 7379562412976084877352) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 140750642700356) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 140753998102616) (lf 3187075) (lf 3187075))) (node (node (lf 6936768500368374268044) (lf 783705508053106704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480269) (lf 954862085102796852) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 140748628738056) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408175)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 9298113855443775946768) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843401) (lf 9371954901322555981888) (lf 1843401) (lf 1843401)) (node (lf 9298240007368015970476) (lf 17180590088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112709673787531) (lf 3391859) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578662) (lf 105565196386356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1098963530625744908) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 140750776483860) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 139654889193596) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802136) (lf 1130512369261789222) (lf 193520556802136) (lf 193520556802136)) (node (lf 2056435) (lf 1071965574777389126) (lf 2056435) (lf 2056435))) (node (node (lf 1333122667058085896) (lf 1144024269602144328) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 98531217821732469624815622) (lf 7822203208151649861676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 17180876888) (lf 1908841) (lf 1908841)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783081) (lf 112160789856286) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 963886876543598676) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 882802293383659532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1581239) (lf 131953610063926) (lf 1581239) (lf 1581239)) (node (lf 1827037) (lf 137999849668628) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 140750776483862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 16912769148) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 810734802398773278) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 138001998282822) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 140753461706862) (lf 2089087) (lf 2089087))) (node (node (lf 3154468875) (lf 92368640737296) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 9371765740242601426990) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 140753327317100) (lf 128108474212521) (lf 128108474212521)) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 16844488712) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662171752) (lf 1153055654421626892) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 10940039198) (lf 9731956877) (lf 9731956877)) (node (lf 417835) (lf 123158724870216) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 91269867290646) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 140749300858916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 1144006675268616232) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581233) (lf 1144001175227400222) (lf 1581233) (lf 1581233)) (node (lf 16443580645) (lf 1130512371275055172) (lf 16443580645) (lf 16443580645)) (node (lf 141304358904001) (lf 9076861042636729712710) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11068532865973856059404) (lf 7822176171160722800656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 9371954891426951331886) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 17180033032) (lf 62129722712141) (lf 62129722712141)) (lf 3227943))) (node (node (node (lf 9740205152083120300036) (lf 3195245) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987297813) (lf 11543707692) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 138004547862536) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175177905) (lf 1062946278613024782) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 138552693194836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 138000521789476) (lf 6376054815) (lf 6376054815)) (node (lf 1144050110474928310) (lf 140748629147686) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005338443943) (lf 1144009973803499566) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 7822320299542938452008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 1153055660595642472) (lf 3260675) (lf 3260675))) (node (node (lf 8707709974640019669132) (lf 8264961079325340647440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663119) (lf 7896107283534492270646) (lf 1663119) (lf 1663119)) (node (lf 139104127639757) (lf 127555160834056) (lf 139104127639757) (lf 139104127639757)) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 61026049810447) (lf 7822320286348798918672) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958031) (lf 1135007169977974838) (lf 1958031) (lf 1958031)) (node (lf 132507057823917) (lf 17181310984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 16443154611) (lf 105564793733166) (lf 16443154611) (lf 16443154611)) (node (lf 135254830145734) (lf 17181138952) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445818464107210014896) (lf 1062927584633487374) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256632915856606773254) (lf 13087801408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074925) (lf 138552827412566) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1044925283906158628) (lf 1827031) (lf 1827031)) (node (lf 66528306077785) (lf 891820490170613828) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486322024707362447522) (lf 1008906383028650038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 9298059825442386935848) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 1153056760375722092) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 9298239956233342550032) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974417) (lf 8855392028460266979400) (lf 1974417) (lf 1974417)) (node (lf 62129856929839) (lf 140753326931976) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577388723) (lf 123157382692916) (lf 16577388723) (lf 16577388723)) (node (lf 778333) (lf 96767426281486) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 96768029392918) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12819095695) (lf 15033172003) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 8855193846986918133790) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675216444) (lf 129754184122456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128104984289447) (lf 116561319755860) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503909063) (lf 8265006130714777223212) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 1130537662458789992) (lf 66527500738601) (lf 66527500738601)) (lf 3293455))) (node (node (node (lf 107763146522757) (lf 3424599) (lf 107763146522757) (lf 107763146522757)) (node (lf 106114751766697) (lf 10604183582) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309182611) (lf 9298239993616737894484) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 1071953477733564428) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 1581225) (lf 112163071557696) (lf 1581225) (lf 1581225)) (node (lf 1827027) (lf 107762541953044) (lf 1827027) (lf 1827027)) (node (lf 1103514964915290292) (lf 792724804888477732) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 900806794946347038) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 129754184507500) (lf 7315726437) (lf 7315726437)) (node (lf 141304358953183) (lf 1153030369411907652) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15772000427) (lf 105562780467216) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 7822320302841473335342) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1130538762373087342) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440927))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 22541129293831) (lf 22541129293831)) (node (lf 92487031301390908245950482) (lf 139649252048936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154714497220) (lf 11811381256) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419363565) (lf 882783596853772302) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11879456909) (lf 11543085091) (lf 11879456909) (lf 11879456909)) (node (lf 2056381) (lf 116561923440716) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 138001863180310) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 8707908128071660404772) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412490009117514285188) (lf 810742501865848876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7379481348182792060968) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901)) (node (lf 1157564759124345056) (lf 140753058463832) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 103915728511141) (lf 7822194185559232315408) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601103884) (lf 7822284277342989189172) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 17180049416) (lf 68727060930637) (lf 68727060930637)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852390) (lf 7822338300747308433424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14966907023) (lf 7822338327135587500096) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590605) (lf 1062957271447273480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42332338626571) (lf 3375473) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098981675319574692) (lf 117659421818926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882133) (lf 738675560435449868) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044239291965446) (lf 13423370312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 140754334023716) (lf 1826975) (lf 1826975)) (node (lf 1693419988130267224) (lf 1071964475265761348) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 9298113868637915480104) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 138004547862616) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 92369580261406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079625) (lf 8855446071655795523656) (lf 16175079625) (lf 16175079625)) (node (lf 69826438291503) (lf 96766418649100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 1130533258372415502) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 108863462883350) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1843359) (lf 16107462768) (lf 1843359) (lf 1843359)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 17181311064) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15637749925) (lf 123156242038880) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 140754334580840) (lf 62129453998121) (lf 62129453998121)) (lf 3490065))) (node (node (node (lf 2617319431) (lf 3277145) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607913) (lf 95668786282536) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327403610181) (lf 1135030259722158176) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 1153029266142167052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6420178585566483398790) (lf 9664225296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499755) (lf 131954281152576) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 138004279394324) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 891809494249029668) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 55528894341157) (lf 1080971123556745246) (lf 55528894341157) (lf 55528894341157)) (node (lf 21475369020) (lf 9371900839435329765406) (lf 21475369020) (lf 21475369020)) (node (lf 7852630117) (lf 134152231018612) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 8707908145663846449220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1417261) (lf 117657408552976) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 8265060175009817395246) (lf 127556839325892) (lf 127556839325892)) (node (lf 109412288176133265261412394) (lf 140754334695542) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195173))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 107762541953032) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363505) (lf 1071934784021905422) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (node (lf 2056383) (lf 13691191372) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 138004547862550) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323383) (lf 891809494383247398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30239724199943) (lf 1080971124496269356) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 783718702192640040) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564758318907584) (lf 140753326932056) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 130304007577741) (lf 9371720687753653223440) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 900818889574252596) (lf 13758931085) (lf 13758931085)) (node (lf 59930162339885) (lf 96768163627016) (lf 59930162339885) (lf 59930162339885)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 9371864802941729341456) (lf 97318524510375) (lf 97318524510375)) (node (lf 1843405) (lf 954868682172563520) (lf 1843405) (lf 1843405)) (node (lf 9298240007368016167116) (lf 140750776483848) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42334217674757) (lf 3482023) (lf 42334217674757) (lf 42334217674757)) (node (lf 65424633258007) (lf 138550143057966) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 1130512367516958732) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880243) (lf 108863462883348) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 14227767331) (lf 1302683) (lf 1302683)) (node (lf 1135012671898681516) (lf 139654083887216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 138000521805862) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1007723) (lf 108863463030854) (lf 1007723) (lf 1007723))) (node (node (lf 57727112224777) (lf 963880284506996808) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1080956277599633448) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 138005084799064) (lf 16577781927) (lf 16577781927)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 100066161770526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 9298113888429124780108) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8560027917512914272268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25839664226311) (lf 3441021) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282405033) (lf 116560447045686) (lf 12282405033) (lf 12282405033)) (node (lf 680011) (lf 10402054164) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 134152230699030) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123158188507280) (lf 1335416) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819292335) (lf 783713204634501150) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 107763951951940) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 1071986465498316908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154485291) (lf 1144046259834699888) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 7379517380278345973806) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 1108015261108060268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 8855301943827497320592) (lf 109962437656616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400632900) (lf 85221546491912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1153049057351761932) (lf 1974385) (lf 1974385))) (node (node (lf 149534722342920) (lf 864780748316999696) (lf 149534722342920) (lf 149534722342920)) (node (lf 516139) (lf 112163608428616) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 135250333057044) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 1071953479344177188) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517413531813) (lf 878297596123529256) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 9371954882630858309662) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 17181311131) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002337) (lf 1044943972181147718) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11068316684945203691532) (lf 138548129792016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1925323) (lf 9298122879135705120814) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 96766552817672) (lf 16040943787) (lf 16040943787)) (lf 3326245))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 16845045768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 882802293517877262) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243022085866012676) (lf 12080144436) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1400987) (lf 123159530176596) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 17181925398) (lf 8523620447) (lf 8523620447)) (node (lf 1144050111280365750) (lf 1107982276497424422) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120682653817520134) (lf 918829992434565166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 7896071247040891846696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 140754334285892) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 8707709976289488486564) (lf 9297942718657935556624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1008905280631341108) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 107763951239176) (lf 139104396091627) (lf 139104396091627)) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 9371900831738748370960) (lf 105015240155279) (lf 105015240155279)) (node (lf 1974473) (lf 9298239982621621616704) (lf 1974473) (lf 1974473)) (node (lf 9298226494919463764140) (lf 1062977062656868360) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 3277173) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512784544503578646) (lf 109963242962996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210438565960) (lf 1107970729880502284) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528306159701) (lf 129749620555796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551816850382935736334) (lf 14362001443) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 6420223629252828135454) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 91269867700262) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 1098987172541661254) (lf 2056427) (lf 2056427))) (node (node (lf 1333122667058069512) (lf 1080976073842098252) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12027736550504384708614) (lf 783720901215895596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 17181925464) (lf 66528037642343) (lf 66528037642343)) (lf 3178765))) (node (node (node (lf 78582687194285503361908741) (lf 3490125) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 97318524493969) (lf 116558836432926) (lf 97318524493969) (lf 97318524493969)) (node (lf 16309199059) (lf 9371909876321398472788) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 891809492638416908) (lf 16175194343) (lf 16175194343))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499305) (lf 12214796342) (lf 1499305) (lf 1499305)) (node (lf 1810643) (lf 11811381268) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 17180590102) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417827) (lf 16912449603) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 8264961087021922041886) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 11812429912) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529086) (lf 1108019660563857524) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7181033515) (lf 94567664025616) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 140754334613612) (lf 132506789159081) (lf 132506789159081)) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 10402054152) (lf 134705007206597) (lf 134705007206597)) (node (lf 202317723713644) (lf 78066802130958) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 11879456911) (lf 10603749406) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558540946620442) (lf 131954818023496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 11811381270) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 1153030367264423972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229502117) (lf 1144006672785104936) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559281) (lf 9372080983420424912926) (lf 17248559281) (lf 17248559281)) (node (lf 15638241477) (lf 107762542116932) (lf 15638241477) (lf 15638241477)) (node (lf 141304358772929) (lf 1153051260267364422) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11068532865973856010252) (lf 7895963147455695224848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153092) (lf 1135002771931463726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 91262015422472) (lf 68726792478797) (lf 68726792478797)) (lf 3260711))) (node (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 11363464594523139899412) (lf 138550008840236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951430) (lf 138004682096648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952553) (lf 1098975075632054286) (lf 17248952553) (lf 17248952553))) (node (node (lf 47830836371475) (lf 13087719478) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 882795697320525860) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 8707908129171172032550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 954862087988478004) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 7896107275837910876200) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 1153056760107286632) (lf 3293443) (lf 3293443))) (node (node (lf 8707709976289488437388) (lf 7379562399781945344016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827015) (lf 8265060179407863906358) (lf 1827015) (lf 1827015)) (node (lf 139104127639725) (lf 129754184122376) (lf 139104127639725) (lf 139104127639725)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 8265042144118633463824) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040681671) (lf 7822320312737077985344) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091597) (lf 891820483057057800) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058213) (lf 109962840309806) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951430) (lf 17181925384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913395) (lf 140747018534926) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777031044682629126) (lf 13422362659) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 139652339056726) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1071946881670430756) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583272) (lf 107763951403076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8486285992611741450374) (lf 107214598504502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311429) (lf 9371846801737359360040) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 140754334302278) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 1153056760509939822) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 1134986279257047056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174915785) (lf 954873080219074632) (lf 16174915785) (lf 16174915785)) (node (lf 62129856897071) (lf 140753863868424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819292327) (lf 131953475846196) (lf 12819292327) (lf 12819292327)) (node (lf 761939) (lf 882790748645785614) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 891803990382395414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 756691606870229022) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349)) (node (lf 14020088513050138345532) (lf 130853695766616) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637749927) (lf 117660831383638) (lf 15637749927) (lf 15637749927)) (node (lf 14430036103) (lf 7822320301741961707564) (lf 14430036103) (lf 14430036103)) (node (lf 57731139051561) (lf 1108013062084804712) (lf 57731139051561) (lf 57731139051561)) (lf 3375377))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 97318390276241) (lf 138549069316126) (lf 97318390276241) (lf 97318390276241)) (node (lf 8929188018558074372242) (lf 1144030862041350228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718443) (lf 1098975075497836556) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 105565331554472) (lf 116561118134336) (lf 105565331554472) (lf 105565331554472)) (node (lf 1827019) (lf 138001997414420) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 8707610890496253411364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 878294296917508126) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 9371846796239801221150) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 138004548419692) (lf 7852597349) (lf 7852597349)) (node (lf 141304358953151) (lf 1044942872669519940) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11745452171) (lf 109960827043856) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 900815591039369262) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 140754334629998) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473695))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 11812429832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194345) (lf 891790796242731022) (lf 16175194345) (lf 16175194345))) (node (node (lf 1450129) (lf 11544059948) (lf 1450129) (lf 1450129)) (node (lf 1564851) (lf 117661435084876) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 10402594838) (lf 15101305045) (lf 15101305045)) (node (lf 140204310421687) (lf 1153049058962374692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 900827139401121836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7527055300772736909352) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1071964473856475204) (lf 16443547845) (lf 16443547845)) (node (lf 1157564759124345024) (lf 1071986461069115480) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 97318390243469) (lf 8855211853688846254096) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 864790092555223092) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930605) (lf 96768029392904) (lf 68727060930605) (lf 68727060930605)) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 11142328842320922066958) (lf 8855355968876922372112) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040648847) (lf 8265060184905422045248) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590573) (lf 140750642249736) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740152582149) (lf 3408241) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 96767426265100) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 1153055654555844622) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 13691543628) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 139653010145376) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 96768163627035) (lf 17114587295) (lf 17114587295)) (node (lf 1024123) (lf 1098986073030033476) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 130852286480472) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 94568603549726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101141137) (lf 1008916275747618888) (lf 15101141137) (lf 15101141137)) (node (lf 13503584177088541573222) (lf 96766418665484) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 778315) (lf 1098963530759962638) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 11811880982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581201) (lf 16107044931) (lf 1581201) (lf 1581201)) (node (lf 12953575599) (lf 6715398556030482104350) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 141304224719037) (lf 1099005864239333480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15637815465) (lf 123153356161091) (lf 15637815465) (lf 15637815465)) (node (lf 57729259987013) (lf 7822230230848925761582) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130534364192292972) (lf 66527500509225) (lf 66527500509225)) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 7084346957107568115856) (lf 98967321215016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 48933972254741) (lf 1144037459111116896) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1062926485121859596) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (node (lf 499739) (lf 12885884992) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 130852286480404) (lf 2056403) (lf 2056403)) (node (lf 66528440377399) (lf 96768029818916) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88255274378863047984037892) (lf 107212987891742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 963857189729648670) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 138005085290612) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099197104318) (lf 1153049061109858372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679563) (lf 918829989548884014) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 96766418583560) (lf 16040960235) (lf 16040960235)) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 138001863180296) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194289) (lf 1107963581577740302) (lf 16175194289) (lf 16175194289))) (node (node (lf 115460667555987) (lf 13087653934) (lf 115460667555987) (lf 115460667555987)) (node (lf 1466539) (lf 138552156323916) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 134150821412886) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 96768164036646) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 56628540203047) (lf 1135014320024813612) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 9297942731852075089960) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1107993270875504708) (lf 1892455) (lf 1892455)) (node (lf 1157563658807279808) (lf 140753461166168) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 103915460010125) (lf 6715398548333900709904) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 8265060178308352278580) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 891803990382395400) (lf 68726792233005) (lf 68726792233005)) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 7896161305839299887120) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974477) (lf 9298113881832055013440) (lf 1974477) (lf 1974477)) (node (lf 9298240007368016167084) (lf 127550328864776) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 85221547114508) (lf 66526963769429) (lf 66526963769429)) (node (lf 16309182643) (lf 134152230699028) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 14228414548) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 16912449656) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 882796796832153638) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072827) (lf 1044943977013116998) (lf 2072827) (lf 2072827))) (node (node (lf 1333088032240467976) (lf 1080973874818842696) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12027664485213765386246) (lf 1134999473396580392) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 138005219033176) (lf 15503777959) (lf 15503777959)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 97318524526737) (lf 105563719991326) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 1008918474770874444) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 1153011673955860492) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499317) (lf 117659958689846) (lf 1499317) (lf 1499317)) (node (lf 1007691) (lf 90170355646484) (lf 1007691) (lf 1007691)) (node (lf 139104664461525) (lf 17181310998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 983107) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9371729702649489375262) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 138001864065092) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 1108015262517346412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3020251147) (lf 139651063988344) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1108015258960576620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326229))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 8855301943827497287824) (lf 112161460944936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 102762089264516544363790356) (lf 85221680726024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 9076861010750892507148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149534722326536) (lf 918823943845543952) (lf 149534722326536) (lf 149534722326536)) (node (lf 516123) (lf 116561655005256) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 17181925396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 1098975077108449316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95119098552453) (lf 900812295390167080) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559217) (lf 1080950780041494558) (lf 12953559217) (lf 12953559217)) (node (lf 6778560549) (lf 17181311099) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002305) (lf 140750776631366) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11068532865973856059428) (lf 139647641436176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663115) (lf 8855446057362144362542) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 11811323912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162407))) (node (node (node (lf 9740205152082650513412) (lf 3457387) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 127553751547912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952557) (lf 96766553423886) (lf 17248952557) (lf 17248952557))) (node (node (lf 1243039678052057092) (lf 13087703092) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056363) (lf 131955623329876) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 747687708499165220) (lf 6510338079) (lf 6510338079)) (node (lf 1144050111280234678) (lf 140749300875302) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952352403462) (lf 1008901984982138926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692805) (lf 8265006128515753967656) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 108862053744710) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 9003074085033454960744) (lf 3219847) (lf 3219847))) (node (node (lf 8707655931444491223180) (lf 7379517363785671557136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 9298167918430513791028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 108863462883336) (lf 132507057873101) (lf 132507057873101)) (lf 3195187)))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 963849493148254224) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646737) (lf 1135012667536113728) (lf 1646737) (lf 1646737)) (node (lf 9298240007367613317292) (lf 140753058463752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95117487743109) (lf 3309941) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512780695877238806) (lf 112162266251316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987498068) (lf 85221680775182) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306159669) (lf 1062977062656868372) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10551960982613777399830) (lf 14362632278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 7379454321087469649950) (lf 8523358271) (lf 8523358271)) (node (lf 2105569) (lf 137999850078246) (lf 2105569) (lf 2105569)) (node (lf 2072701) (lf 1107994371796418630) (lf 2072701) (lf 2072701))) (node (node (lf 97318121824421) (lf 1135019269370642508) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430052551) (lf 7084360466799689891884) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642341) (lf 1130533264412213352) (lf 66528037642341) (lf 66528037642341)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849705) (lf 117658348077086) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 1008922872817385556) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 96766419206156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953493673) (lf 138550679928886) (lf 12953493673) (lf 12953493673)) (node (lf 1810635) (lf 11812429844) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980628) (lf 1062977062656868374) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351843) (lf 16913031292) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 819742001653530654) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 16845766744) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 140753864360052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 8265006131814288850990) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1099009161364930670) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293463))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 90170355646472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 202317723713640) (lf 96766552866830) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11879456911) (lf 13087522846) (lf 11879456911) (lf 11879456911)) (node (lf 1564861) (lf 13422755912) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 11812429846) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 1062939679261392932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692565637) (lf 1144021519011135528) (lf 125905692565637) (lf 125905692565637)) (node (lf 2105537) (lf 7379472340983537303592) (lf 2105537) (lf 2105537)) (node (lf 15638241445) (lf 138001863344196) (lf 15638241445) (lf 15638241445)) (node (lf 141304224686305) (lf 1153055658313941062) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 97318390292645) (lf 756683910288834576) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 1144009971320422446) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478765) (lf 11811340296) (lf 68726792478765) (lf 68726792478765)) (lf 3309863))) (node (node (node (lf 1006739467) (lf 3260781) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785700) (lf 139649520484396) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122060220809414) (lf 138005084798984) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303419314353) (lf 1107982274886811662) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47832446984211) (lf 12885426211) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393833) (lf 1153049059096592422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 8265042157312772997160) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 1130533262130511942) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163))) (node (node (lf 1433647) (lf 864770301345923088) (lf 1433647) (lf 1433647)) (node (lf 1958087) (lf 8855446061760190873654) (lf 1958087) (lf 1958087)) (node (lf 130307900154029) (lf 130853695766536) (lf 130307900154029) (lf 130307900154029)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p28796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x432610d902ea18f42dc03b50c591561e4c03b41e183d6078417d50c39fd220a2860c8550fbd42fe828886ea17b185c85dc5370d7d42e61b18553089a0dea85bc79b216b20344178398872f0d941cb448586ca20ac1cb44838906131424250b388761202858c68d0ace1502857c44f06f542b60178076a14f0a5c85350aba13e20aa84ad095009e21d403b879990aa1e62854c55b0b89429e09c90a48f4322843d050a58aee015c0ba50a38d1a1be2850c7dd213f221c3de4fe780c23f9a84ec50909013fd619e8ff497470f2c2ae85be973f2e8c5f48309173d2e8e18182ff06022e8a84dc4c109760ce43a646c9827e00fc0b046c3863a13dc822461f8d9214a4361461b8c3e149c30d50998e1e1394049903f0bde076c84bc8b70fdb22543f64c178d4e1aac60b47ef90361fba84ac5750b6d424e0da8210a123020c052508f8d1a1b02846c68d0ace1b020c5c3370676062a845c5270ca5422645588270731053e09b803303a6053a843c68d2101421604180cca1071c6438b87688df71a3436246f78dee14c437d43e5865e0f92405c8c905ba206c4054801914e2002840c58d0e861bd20e1c1f503fa070c053507f88fe1bca83ec083014d41ee08c80a6a0f310f434c50778286070c01250758afe013c1cc905d00f141860279060a0e700642a050718b060e661b28398a0df0d9402d839aa0db1f4444ec887113941ae0a085910a8141a63eb8792a0cf01d43e6c7cd20cb22b43ca50638fae21ba830c3650732417e03a905d904e22ac3c9505b8382089a447c70f111d41662a0871b0d26135a82bc5850b8122c618d83448f0b22c43c288590a29415645a88a58e121e1e3c388a48e43137c390505386c60de2828c8ab104d413e09b814e8e471c3c39147218e1e1c82826c70f060e1c8a825c549077216da824c6bb0e69411e2848126815b143c19f874e815302a400680aca08b40e428a50438e32141c377874ca0530c6c81450418d6e1acc2a0503f861217bc393503d8606137c279903b8a2e40e61a4903790be218440b43e5838208d411643e187c212a41f2503589b61254289503386661d3a808c477108a1f1239bc4ef0e6d402e1ea871d0a16191c3a782e90bad402638b87350e6e1a342b085409d5b110c200847e8eef1e543bac0090eee1dd2737c5170e8239b67c788569cd70cf43a84e678aba0e2a732c84d0f2d39862a5814e80cf012c033804f009a3a9c75680491cce08640678e611cca3aea734c3390e9539961b0868304ad39860258067009e013475381a31d59019e025804d00923984033804b009210041ff8e6c80cf165c0a080472012019c0d181868fab1bbc3b64067a012012c02480470432019c3ea81791cba39ac1558e6f0e0639a272ec6810792171a033d00904320194033804b0092402c0bc8e69055639bc72e8b830af20f241e28e6b1cca113c808445d88b6117426b50318a2204d2817c1410b1606940c34221810a0884066502d8ab61702808c00500024042815c26f05f540a61818348a04f2bb40498a7a8ea31c643a8500b8096013c02480470282165c0c481a32015407e1b5901ea04b0dac09f80430049408e21d84d6a04314cc292901f8726104c1c8501d8cfa3c8244fc4eb09ad1ece45687b2910322ac440477f8efe227a80dc56b00860e3a7cfc6811f3d39862008e60a033147c09a50179096405645687cc8fab05042cb81a303111e0e3c187d48f6f03dc3c187b6a0270094043c119010d085e0678134842b085c10a82faa02315242db8fdb06f5401e42588ad0f6603da426c88710993ffe20090068f833ffc3e0500d8c4208b2804c04b0092402480647918f821e44807c8570a2d4036025804f1d59402e75690098802398a803c3ff0459401638c818b0b2216543a850038ca24006065822c9fff22fc42b4ffd880234e27fdc4eb08c13fe67f285169fef04ac5244ff58e32142c328874e9fe705042cb818a9fe310ec2334fef90421ed644387b490fb228443e4fed8d1a1afa7f5c7170e6d3fa6456881e9fcf165c0c44843917e210a3f4c8b30fd13f967cc8858908f218442348458f0e21127f1ca4902562b4a7f0c4ef07ed3f7e1858fc09fbb207c456884a8e971c643a54fdb903e22b44384bbd863e0ca45de4fd98d4e0c1c3924fd78b563f560a48ed0917b22f432e4fd38ff6229c45a4fd1838208a27e7c5870b7d3f360e0861102b207d22e4c5250de9171e2e385250b913f2e2c686f49f93197c45ec8bd117e2232449c38508d11e2e3c588929f8f0ac47e2c2ef04613f0e0a1814505f53f060e081f89f7f1c5c18986130e713ef62d5865e9f770c647d04fb98f161eac0694fb79f4a0d123d6c81701a61e363c687ac9f6b20443fcc8b30ff13ece1b7837109ad3ec6246843708b13ebe21b84769f5b099c7d44fab86062b827d4c1c1061e0bea7d3c70f0d4e0d143918fa59f3220427d1c31b06322ed27d0c25d05393e7e0d782569f3b1f2c3ebc8ab0fad21961a582c890330d143c7c78f10311dce3b988650a451fd644a87f48fe322fc3f84f9b8876118a447c65d0e4e223c7ccc8b311613e5e087831d069204847cac80f1f2722fc3e04f91918e1f2643087c89f1f22fc45e4f8d861e07d21a6c349069722f445f880e85930d34164834a8a37043c27b831d023d146628d84a50a313e2e2eb82f509ad) (q (ReplayFast.packedGroup 6 0x457e2b48166a2bb12ec240515b861e3f028acc55f02c9431621d90c4a2af113c1bd41ef83de05828aacf5122a7157443651518ad6059a8a7c6810b8545362b58164a29711bc7b5514980720d8c07588ab21fd451e80a81508fa31ed43e851458aee064c0b947ff8f2a1e4c80a87d702a2413c0b98175060a09dc0da83210ef61ffc14e4a1f809a064c88948ad943e28842448a18844b08944564445888a1a54077511180b24442371c68721721b8c4278820a287215c28a51418a2a1e2442c50798b2a061a137c26f20f1062e0c5913f8a1a049a89ecfdb0b6144ee2c285590cc6170289cc5590b8144de22784a0a26b19a482b51318ab643da88ec3611dcd19b61ae866d04ad437e1ae8258a19b1f7c0bb50cb8ac60e4a251c4a31035430676a90b18d1a447284cc55306f5425676784711db141fe2868337024d1de63bc80baa09315741c7503f8b0e1712802c26901dd1e8613680ee8ef31e843bc4fd98a1e049a7e6c3d3010d340667f8d0109ad3f1e19a8fc69f17203c1a34e61a182433a45fd071105e1f840b948b3843622b62c8818691571ed400448a78b2e0ea2451c5890751228602d90cc9137165483f41898346062244cc3b721290de61b18378912b15ec865489386124262443c141200921de38e8f8a90db0dac89a486b86d642c2434c1371cc12186387903e90bf1c5c824485589d6224a08ec10f0239048608781208e531c3c3944153826e054a0a8c13702a1048e0878122823f043c08f4177827205da1cdc365073505ce09c817282e304e40b8473d8e221cf239fc7110e7d214e1198fcc90a31c3c7ec47258e1e1c921cec36507391c9e38787268e831c443a0481b877244c2401c81b10051ebe40d87ae8fcb21843f2483d90c2217a406c86110791e0640687808f3720343cd477d90aa1df2416c85510591efe42a87be8f4b21543d245cd912a173201ec895007920ee44a883a906b225441a47e3912a1f8a3d5c8950f5520ce45388328ff7229c3fd4809916620223c4c8b30f111dee459877a907322cc41c468b917e1a2a25cc8bf09711ff645f87fc909f221c45141bf914206fa132c8ad04c91dc645587708d172264345480991361a2a2e6c8770b99148e4368522900f21ac29147f790d2148a25cc84f09711f9642984b88f13214425c42dd90120b723bdc80705b909963fb8264837f1f940df403d8f1200f2004c77b00111de63bc80088ee31dc4004477d8efa00223c0c781001142f639585612179015602a90dea19f016c86742af876a0aba0c5c141031541e638d9078829f15440a7507180b641c2823c115208d1cde38b8736a0671c648194e6786d6399a110c05d044103be08b80ee8d331c6c34c41cb8286072a3a4c7190e911d3638c874c8e9f1c643a741878282061a0c2c1410309059e09f816682c704fc0b14165827e05920c1c14103050e361b5838c87270dac1c945d78e3a175a39ac7170e691cce38b87328e631c5c39843a986da0ea2139c14504e5111e1b8844682c304fc0b04127822a049a39cc7170e710e3e1b5838e87170dac1c5510d8a164432874c05d21d1410e19c9042815b1c640564ff380c23fca80dc36b20353efe2778fbea26b0fb41c75133804a14cc0c341fd887611f20fbc1f705c207f2852c6570b61428602b813921da428485250af877242ba898c039215d44b62b9912d214d43962b190e49f5b0cd47d647e1901a1f821bcc03501260de2855c11b073242ac082511d8b1a4472897c58d0b9e1502896d0630b6d44ae0ff80baa25305041558595030906260a08189030e0a8c10a50d98282436286ac45510b221064598840a11b159c86a872b0892423413a80f8a15f0d8c2a490aea24f046c09a511186ca4442892c5950556428a891c139041205ca890c45306f70d8c1bd4175827205d2865c13921be0824865511f8aea42da88ec7430de5446e0688074a233158486a51178aea0e6288ac04b22261ef48765113805601da062c0c500494446237839aa1b3165486c510f8e561852886c6511cd54386832807688f711ec870510b8fc2148c406886c881b103426b48678c62148c44188ad10cd44262758462800f001c05d4e6f89ea39ba43dc8ad10f5441e1e784d6a20b154c22986b0a20702ec3cfc8ab0f3d22164508884900b22fc40282dc8f7b1ef44438796a2030d6c12c50db8b12436a87fc0eb21fb113c01c80f8a1f711442504fe780e61e6c406882f072d11a60a08fe688cb119425e8468a1f31dfc358439186d60e4287bc5870b8143d601c844f01d60dec085881d0f7322ac3dc50f3899a11f2872c36b0082439240fc1ff0c61128e40f844f115a212c25150f18b9617ca877c6950de943b6075810aa1d710fc26b50e9843240ba873c5330a6a0092860d0c1105943961fa838ea1c7012c03b50db8aba436a870c47909ad431628284d6890b1ef44438484904f41c48628826a1bf15ec1cc50b5a16a1f82157c04f0afd0ab615682af05f5437645688670a45208e0a081888eff1dfc411407b8b120f1c2ae85c480f34194039400180f2000403d50db878e16fa86cc2ab0311435e1b1802f06f542ee85d8614a1ab1a3439586bea0cb419440f50d3805e42e2868c1390b020a5c0ba50cf8272160c0ba50cd86ca04e42c1817507360a3c23586f8a19720b486081728aff0d942bf846d0735) (ReplayFast.packedGroup 6 0x1248a5839683cb388c1d583b103ca170a0d1c0691d1a388c0d1819f076e0ffc7ad419f9c4601240728e57033e3ba40168076833f388c0cf81e7007e05942b590ad1ea1068e7118e8d0092068a0d5c5370a4e1b120d1ce230f264144034821b0b22068c0c380611eb60edc88b406980d23b0a072c0290092446a000c067000101a60f78e2301ca395c0148069009606ac03b482783520a2c0b341ab83563cda3e8c043072106ae3c9879f20a21f5c3e88ee91c46012c0f780e51cae01a47bf81ab1d1a015403f80d103123d6c78088270b2e067c895818683571e4c82881ef1efe06ac7bc857108020e647ad47d19c46012c0f78f7f03563de42b887d11eb642dc03481ef1c46039472b804b005201da3e8ce2301ca395c85581ab1ef2152c711804b03de039472b80291efe15c403480750f2a1e4c3cc90150f3e21d443485b5039a3cdc32a8f8508023a3403f80bb03fe039c3e841ef9c4606ac0f78f78904f06ac7bc8f7f1c46018402f8f011f3e3a32072c1ab1ef2388c07281ef877e3daa0f5c1eb02a1039671180e500963b0a072c1ab1ef207bc774854b104e3dfc2b880691c4601dc3ca87930f3240543eb887510d216d40e686551e6e3e1407290131e020d74436501383563de4711914503fe1f461ae825483df209c0348e230fa23a3402480770fa23a340f78f368fa3036401f87d083df388c024803f03563de47bf87930fae07bc7808f9f8412451272ec3c5081121b60d1825883df36e46da819f03dd209e711802b1d451f4684881e71e6d06ae0d58f368d9342243e5440d8aba0f2c204c04110d90de62ae916a86af1024206434f8ab616fa0c4c57d005203440c441ab835e06ac7b5421587620e620d5ce23042a388c0d58e5700520d3c03483571ea215743e8856f0b12431c7ad43579c4606ac72b8029069e01a487086c91dd2155c72e86811c4606ac72b8029069e01a485c83571f021e542ad90150b86413c2c48379104e3d6a72ec3ab0d923ba471181ab1cae00a41a780691efe0f2c1e48f511eb6155c2bd882721121f2c40e8379209d1b2671181ab1cae00a403486c91cba15bc2c48f5b069e431c7114e5d8abe1a042e186c91c4606ac72b8029069e01a47bf83c91eb615ec86348279efe15ec71181ab1cae00a403490608fa31a043d1c3cb0b851b262af87a287a30f442eb43579c4600a403b8071076203448178f5a869f388c02680491e0243a4746421d9c4608563d183bb03c906ae7518ec31c4600ac0d58f6a83d71f4407c41ab9c46012c0d5868100d23dfc72e85c71eb60eac2bd807720ba44420d5cf7f034a3c042be8e23009a06ac774802d00d208540b982091d1a10047ad81eb104d0856711802d0fbe1e6403b83ab1ed60eec7a8804122a507ae7119155076201047a841e58aba3d420c4c20900ea41a40b940699efe388c6dc8db5031a01a400582151ef208740f28e57007e3ba40c78f011e6e162c0c4835703d603943408258843b3cdc1a7821d1ea10d3e0c6855d0f45087671183bb1ed5079679b82151ef2009c005834f1e0215f48098f5b03ca0d3c78090131eb615f4711804d0d910796711818f1dd2157c026800f031a36e46da80cf01a23a341ad86811f3e09640ff821d0382056c0f282fb0b8214c4139828f216a05da809ce23202642ae068902ea027388c02680730f261e7c809902f88023a32809ce23009a01fc10480ba869f388c874902f1d1a07fc024807f01a201cc8818792842b009c005800d031a388c0c98571032a3c0479b8ee9008600fc7a88ea31cae0ef410a8f5b1d86388c02780eb22023a3410c80df0306033414790aa842b152471183bd032a3ba479b81931e0206346dc8db522d2165c7468189009203440f2828700e6058c3ca85691fd244847c04069831a3dfc7118db91b6a085472b834f00d23ba48098f7903260edc7808f3722e23d6a809c0691dd2157c0c68f370f473dac1d58e23076a3d6c2c4914e80d3388c034806f0756395c0c68db91b6a06540c78f791e023cdc0a0858b21d23a34761807f22ca3d6c1b6806108d206240c388a3051e0b840ff846b0a0a02ec3d1909f0216120407484cd2025459671183b51ed50d3e7118029031a36e46da91651eb60d3c746804901a201cc3c9879f22da3de40c981951e023cdc774917180c2165c0c4916f83ca0a1c0b0516d9c46034403f804922da3ba40c78f011e6e0184895902ea2db16240c6855f0792170c3408f36a2d70f1c1c7434fa2d20d3c7bc516980be063471181931e023cdc10c91678b2e061a8b2c18d1c4636e46da91011d1a0d3c7bc8193032a3c0479b8ee900ba08640c1818705460a9c292916382ce0594143915983be0bea1a7c18d1c4636e46da8f3701be43a4780818f1dd2157c0b3816503ca077c14182fb043a0d3c7cf51018052034488046c9a2c20e6210ac18d1efe388c6dc8db5042a3ba40ca818f005a3de47808f3721d2162c74686c9039a07ac0c480611eb6455402a8829202a4404067868106b6095c0bf85c1058e150c13a8152a2ab388c1d583b122a9440602491628d93388c10a8ee91e6e06547bc818d01ca1a048804215831a388c10a8f0103263cdc7bc81e722b108560c68db91b6a3cdc0f7c1ef03ce059436485250a4e0a0c0c48215002a06140e582a705f5458e02a9161a0ba01ca0f7c28703dd))) (q (q (ReplayFast.packedGroup 6 0x34f44a983b5077e34e46a084010b123ffc652804901a219b40c6818f030e34424a9cc671a7a010c67c81d3004e132c2688953031a063c68890d91aa2120466f847114e9254e4a9814e92c7323c6a284d5098613441b983db07ee32fc69e8461089e2b924b0c27521f91f4e02580708cdb053c33687d292a71f4c3cc8000911331b40218c5e905b20b444442cd89ee0b324a4c04b21d91e8e8dd87a305c60bd40fc84d5022e0bac2618119022a35146478d4919f2258c0e983f706d600940a082291a2225841048ca5083203323d1c2e305ea07e426a8117098604646a28c8f237633e40e9896307ee0dac01281411a221e8c0c683ff029e34e43e5858300b61f5c0b981151292101420c8ca5016e234a3d1c1411a2214d429689530322350433387a292c733e40e981170232258c1ed8d3506d600940a0852d1a220e3c1e58c670362063c4a951bb991e351426a81170986046409f9025004a0fdc69a83db122525a618e834692c7045c08c896912d600924b0c1170232258c4b0802490bf13b4188885ea3730a2c0b14603892a125c50445f78bee180c2a051b786e20db423f51b58ac6158422f51b389be44aa8d8c347235f200440951ad8e3a174e2e984d68c0318042fa8540a3571ad435c8540a35313d471191a79cda1452298c5310a4a1b128d2c60707ed388e1928e22a347146406987af8f5e218a166c12103bb1f0428a41d983ba0b340ec51a19f1e3e4c1959183024218840578410a1e714148798410a33f10ec8cec505073e11fa8cdc331067e1db28ccc3cf07ed465e2cd81b0a2cb0c048b24ec79bd23b940c98ec6845f1944115c22f05d208aa8cac5d91fd5464e3ac91918c8645c619e874e916f1a9c18485e70e4622d445b87fb0fda45c28c7c345231b0d2c39f518b8b2a06128c4c4df10a1461e0da889281df110c0774fd786ba3f5a8c2c30d1fd5060e02e8182a3070cac27e8740a30316ac799517f8a0e40ca8bec30915c145ee2b28164a2f31394393480b8e221b5412e880b0e7d4036057900c8fcf20143f381d6a2ef142c81951758aca058a8b9c16b04153f4e7e9827ea2e305240eb916f85b609fa8b6c6290e7945ae26d84970a2545a60b185690aca1ce2711c4f51c45116624b8458a2cb06d40ed51638bde1394394486189ca21823bec77d100d456630285f90a81422627c9088a2ab0c7c39f5153860e1abc39250c989d20c4c281875506723fac3a6874f0bfa432284cc3132131026604f8098a29f070411b80c10ca20cf4116514b8c521d0204cc099004945167db8724a26b13f472b512b868a44867d28726901b20341ee511b82d20a6a091c32309f6040c36b8123053a445e40087c4a13313a484c51038b22061287dc643067a08a402e822ca1d343744144ea38daa1cfc7518706a193163480450c79f1e1d0285ac43f01dd42be0c78ef0a1571e3c45450998ebe3daa844c6d30e7d41a62d58660a0bb10ec23f502f8d561c22809c85115393e160b5829a9f031b547bfc5ab0e0d3de602e8024917b18a445e4beb8d4a1a9c5f54f6b8c123faa7adc0a103f122f645e874096630ca41958b309ea3124428c4f3786561cfc7c881209e03138c35287249dd312bc1f14ec38bde2c4a753c7091d471e1c46141cf839e1dea746c6df0e7d395e1928e238daa1cfa6f7c25d100937862c58184908f211c463480d901a22e26eec56902c536e645b883b07c536de0f981c50c2936ce2af81628fff1ffc6d9805b00b237726d9c7ff1bde015c6f047ff809601340278ea681c301341da858300ee41741cd406980d210140704001800201da3e8c5030e9909de87090b8844b00ac8899065215d081e38290fa8403114c84c41d180ba08920d1c8050fce076a0cfc02b0776455a070ce231d4600ac0cf8f011d1a01240d18f79032615dc79b8f6b077e287c3ca87930f323fa480a87d710ea42bc8a28f5103fe36e42da86551f0a0d747618ea303463de479b819f1e023dac71183bf143e00ac3ca8fe9215e3d446dc8f8506ba068c7bc8f3701c2395c0cf8f011d1a388c0248f6b077e287c3c987d7228a081c100802b0f2a3fa48578f510f3221d42bb81931b6636dc2db87051f02159c0e887d11dd1074603f85770f2a405409c886902a21ffc0e8827701d620143ba880f068a240a761c25704aa06a40e688691dd136e62a1854b0a8e3ba47c087d18086209a334c56b0fa108763338ba28347067c7808e231d863ba40c7802b1d1a01240d180771e6e06bc10e41a3834606bc79b41a39e6e068c10ec21d1ed5068e03486690f2a3fa47b58e230056068c2a1855d1b713b0e034855f035a44d479b4db9a2ae3d426dac2fb0d2209ca436c1871f5a208a336c79900e10a9e020838c833f067c79b42518ad6010c1c941df857a3fca0d2c02920c1067e03485911c4636e46da821b033e06340c38185002a002c0d286691ef2065477482a7054645bc17d81df03cb17540e541a580d2086c2c8818d030a069429386530a160ce43a681e51ef219b40f7c41f0b8d0796034821b0b2206340c3800b030a388c6dc8db5032a3ba4151835d22de456412841a580d2086c2c8818d030e002c0c28e231b7236d40d28f79032a3ba415382a322c506960c681a3a0ae01a20cfc0690b223a340d18f792192069433480611eb63b0c0f2819f0f2641447ad8e231d1a) (ReplayFast.packedGroup 6 0x1566a280070aca06340f4816304ea46e48bd804308ca009c005803f028e132c26880df21b2120402a819f00f232ac6548c9f195e329c8e38207840e434a0cfcce919c632d46738cf119de1c0c2a4819f089e1a1c87c41ed913a1ac203cc04903da36246ae8c971b26471c0688079199107b60f684711b4e35bc66a85490433067c103cfef21fd07b648e820719aa07b464e42078092119408a82071996334c6628c8b238e15cc38190d3089a1b8c1b1807f104a2d2407d8780840f07b464c8c9b1926471c38190d30d0e1dfa0f6c04901a201fc8a48d611ad6471c1038e6500e5015626584d10902009c4448c7318b2315462e8c5719020d8c87f844f01d601fc02884710f6226843b84007800e039c02a40df80ba037a02ac35b2381001e62f8d2100aa001c005805d23ca07b406780d11a1632620f6cc5f1a4201546c4800700c235ec23783b51a0a00b40258fe6800f063462f8d2100aa34140168d890096132c26890d91b4e12040f680070f2601cc1d583b5114e35ea003c47100960634828879f0f720abc6bd916708d207fc10c828f23ca001c08541ed98be348402a80cf23c647940688c9903da0fcc0544055832a340c62f8055077e063426584d109aa002c02090d9116632342408da1194233fc1e288a69943440465080df81be478a26ac04b032a340c62f8055196e00ac1b583bf0282135408b84cb0986134408c91d5004a340402e857523ca4444417879b00e6033c0688d0b191901560ca8d0318be33f465b83bf032a063426a84cb0986134440d844f103a2084828884d19b2342486c912900c2017410d8d0123ca01546d04cd9877e1c0c250847119b119e633c90de9a1704648f04d079a4e063c6834cf79a16063c6984c5f99ee317c63b51058dde0ac23bfc77f22094796655819519413486674819519b133de67b8d21031e341267bc193032a33da62fcc610322317a8f1c119022a086406651e183da02920b2c56503e205928efc3f320f5477617184c30c3618642b08734a2f707a48bd4dbb892e2912413c569104d07ae2aa827b03d535166a280e706b640646dd51db9f3a413a8ecc2f505c6046405380a9007e07d28ebc04f103a414410a51d5822e04640a080610049419e2ab803b20ce413a8e9c3ab00e5474627e8120a39f15140c985b4a39b3e541a351cb9a820edc69c51c9822a10942108134a38f0ef41df8d5ca2cf01848b347ed8fda20526d0cd07032a36828e2c1150269470e68881931a8147066429019822a4062455c8ab01f1337e23780e092c300ac64547b3878e323c3d98ca501a2319a3d9c00b0996134402f805d18ce34e46888cdf0f6634f423f83b508de2b623d9c0291a7a0eac2c1911108de20a407087b3031a064c0c78d4119f232fc2af83cb02ce03ac4b08d34a37f19c42e051bd9ace333c10091b91b7d3cde27e8f36999308048698cc8a26f06b40225119805a00a4646508d8026150282fc04f20be0aba835c79500e126563328616800300a40004953809e0e6a336c5cf20d50f1e88c83c71a8219b469e908d237e337c08b811912a600941b5836d1a720f34237899492a7254c6a05119878e35048468117099604648db802512a704fc0a08cf91a2206444a9508d9a7a0f1c6a0866d0996134488c8d11211a354466f8481226e0eac1d988a71a7144de2388703237a319c87381170232065467c90251a6a32fc0cf8fdd226d46f687391c122c1423687380270b2a319c1df91bd1a6a423466f5119a232337a8dfc3ab077244b669a85bd8ac616f288cd119077e319a88cd1bf0aee439c17a82e3098613448968d51238216d42db86550e0a35346aa85610d1a1cac88c86c1051611840f983850c35470601388750f320004633512d8e0644b28dfc19318cd46f686c818d0342000467c87951fd2405485c837b02a2353422482750ac21bea846c04b077e439c013801109960bac0218cf9197e065407591130f2a1e643d9901510ea054413d8d4d22c2354434682ab211a21ac37a85cf0e9d45862b987030b6d439e2a4854b1a6a010c67c4c6d82b607ca4b1c04b19bd254e0d888e08b7b0fac1c743c7991e046408b83c70b7a00941b58d35006a0db469c85390a7a258c336855905ea0b8c3398d3d075a254c0f98cf90c32155c1ec9053103a1f5c8288c67055e35442e0818d034e22846884953835a17022decd3d191e04fc67c803305c60bd40f9853b078e258c336855918da254c2de861907b20eac09f8cf907960f2469a8d390aae439c40e9052a27319cc2df4c6d98da319a873c1411a22160c828911119bd31b609f8cf9028234440c788e092c7045c08c90e6878f19b464782f505d6009c1e38d3512c606346338d3d077644e42c2858b0b12161c68882291a7235440268c6d22c20aba89cc673227146ee2ac87a38f46170287ec04f07761e543c98fe920a2434c2bf8d4d0d1a35424b1c3c71a6a34f426184d1197e0114230844f035a29621e3c66d008633e46338cbf078e258a636c119022a033c06880cd1949258e63380271a7a0f2c4a9858b0b12161c6888d391aa211b407049538ab2355433885be8f4719c46aa43c7899613440c6818f1a2243642c588231aa2337c147804b1a7a120423890ed213e20ac1578d39078e228a336c2f505c607e43d18d45191e258c69a8c67008633e401382f505d6)) (q (ReplayFast.packedGroup 6 0x2e3c780816b01f23bdc3d88ff3030a4144790856f222132de0fa8cb585060bea657c50f067e1d42655c64d0a8132a63738540994f188432f4c978bde325a652c1c507a1328618c8fb6917713ec09048938c920f4240cc30310c2224c45d82d51031327e19b82fa993b040c27d811e993717948bc4c9986fa119264bc09303b518f610887f1101d18de31b863d0a8118fe0e081f48c7318e431f8540917b0ca445e4c93864a3a8a647c7111cdd0a861d782a085e30efc1784c8d8aee473a645c3032365116626d8458844b0ee411244a38772128a644c32922951d9e2798766843315c410c417d8a8e05f2072c55501c9085602782148fa700ac3e94c8189de469250fc3bf143d1c4e0268f9e807300e48ab468b8e261a2a2e6c7150b992026389880884cb04f413241bf827606fa4a9c4fd12a522fe19288be98ef138c8a94c738776434a100c03904013186184916298bb0c0c7d34c599f6e4132455c50d1155229e021914c80c301844534c57866640cc897874c98ab3e3c4d0c4fd12a61b2c240496389ba145a4b0d16f03a9254e195873e917f13e474648b386020d0a455c33b0196049a28dc4f50a2911de27b8491020611dc28d84a703b922863ad903291331dbc7fa4895a022047a444cf8f0e821cf4259829310091ed617482df048e07d2018c07f006222aa3d1c4f70e22145c73788570c423e4c1f280af02411e7e1e78fbf0c263f840fb85670086407c35d81668f0314543bfce6d0e7d1d9e2448fae8d93143c19f874c8ceb40dc28b46638c8202b2041c229045a020c7bc45bd86063c022a9c6130e6d0fd63c8812087e70cfc7ec43a386320d0a150c02f0a9215d403b88990f2a1e4c7f4905106f612344a9429f85420b4c14f42f18a92434c382913c8433151485241f18076155c1bd41df89d60f3c86241a59baa39e40c98e7282e7045c08c81728313158485d417d8ae61bfc2db40e584f6054206dc3eb0c2902ae0d790f6808f011c633407580b6062202fc01b20e5011e6a280db00be34e4072804f008e156400381190ce6069469a80ab1a7a00bc69c804f099613441e387b300ea417c3c990fd1aa21f5c828858711421704688817d08fe1be20d2c3cb0b7903961d583b12259036e00583c7008234d406d83bb1a79036e06d8d3900bf011c02f8d4481b7002c1e38d45008e001c02781a51a22036c2c280e503fe062206dcd111a92036c44a8ca4834b162c0d391ba8313160c45f40db85ea0bac11483c70232045406d80cc81cb0044009855905c6130c2e786630a82194c07286150146185a02fc5890ab219cc1e485be808f3514023805f0756439410c405f80be35020b9c13f007e009202fc04700be05cc6a28d350ac63972055c3f323be02ac06781cd03e206920b9c189000e34440268173197d06968338cf88313017c1ff82f505d6062411681df22cd06261ca8ffc82e7089469e405f808e35140b985cf000e351408c8d39009e15d40c4805f00ea1e543cc8fe9202a21d40d283f3015601048738d35197e16d41bd82010caa11246a690bd23b906960038d45039a07c44348cf880bf046402f4189809e351408c80cf0312009c01780a707ea34d20c4c0cf1a8a477c067818882e7011c6a28173019e34e402791df004e06262ba80071a8a00fc67c83f301520734364886882e7011c0038d45023205cc02fc027005e00b469a8cf907ea07c40554047878e011c02e8d1100be472c6a081890aee1ecc00390611a7106260148c8e808f017c0238d3881cb03940c4900881cb132c17582f109a21a64395874c808f0f1c02387b3000e35041db8575034a15d41db8007191242dc07242b38a92414a0c4c5cf0e8619943294173a39634e46a08d490ae2418202fc3c700c2062402f800b000e35141ff82b302e63442159c3c50b7905ce6a49119078e011c3d981730fbe1e6403a82199a820ef469a41738afa05cc1048ca483130f1c02f8061008e001c6a283ff00f2352469a8d11194a350464783bd031101e61e2807881cb01d40728960840f3fe4393407987d6406a003cd45031a001c03c8c67238608640b283c700c2081a10ccd41032a33e2103cc6700f206348e58d391a82258c0ca857519f20e640b2882f0f66323c3cd802900e501e61038587031a156403c8165078e002c0b384cb05d6134489d90f7207e13548e4874f05661bdc1d1847e840f081c17584cb0b0a1d446aa867106be147c3b64165807e059203cc21900f113562ac91be8433162c103c559031a1e8a03ccd1119f2063c63340079a8a01e4003419f86ba1d9a03cc079033e135467b867505d6132c10382190c421d442a944d5831a13522a9c51f06ba1db226ac55903d219d426a852f0c32104c2e344d58ab219d42e04219831a44ec0cf80790ab206346838d8f1b8645ec0f48055199e009c0b18d67237209d41dd8dbf237a1a1c380877e840f06342ac867521ed067e0c685590cea037a03cc6750ab2063403c80df8b16170203cc6750ab231746398c61031a132c17582f109a243dc24082b119020a5c2388ab680ab010c8bd40079a8a063400381470aca45ec0f491b9004e010c0b1827500aa01e44448c7718e631642a483b922ae20843da90ff18b901e606f807919d2064c66d40df9b12064c68e407980f2332c6d18d610aa6086203cc193238e32e469582071a2d) (ReplayFast.packedGroup 6 0x456467885409f5f141c3b791709f4f1dbc0564cd58ca244342ca8cd489971344265847e99a70cac6694f9f881e120a732ce651c0937ce25d84bf08211cf61e78410830f1cf46f9405d8b2a01740c34f9183a20fca7c0c5c120ae161c3a54f798b0e1bd2751c5a90cbd00c622880309adf13ec19588bf020635ba674c32719d13a3619490888feb071467841278a1a33fc09340b5816a2b2a3e3c0b7198a18a43fa87c699a707041138fd1015e188466991d08c8b02bc322822c9cbb440c8c5874a9bc338fc6fc80d11ced363e7938f230cae3c9205ac341016933a63148cc519a73e448c1488b867a222a627c25b05192e4e27c8c888b4b08e40e0833b0b49268619c8d48910f462c7f984828e7b37ac0c88e1e8c5b41b4358462b8a1e0cfc44345f186061c922f6c6ef0ea10986259873e81eb203c16440b581ea065c4d0831f05860adc627880f1f1e17c45858a5d15721b544a9892915d229dc52080b511562a3a05ac093101e3e3c4088b0b063e1b5439f84b312a61cf484487e90ffa33a40b58b930c5618b409e826104c60a7c05a81070f7643742f691648be3363c27780f513420c7c62788130f0e0adc16183110e7617c43b68e5d0e6917c61ec8d308b4b191480042838d96254a0cbc30114ed03d66c7831113421cec16182b701ea1db41648b0b16122054409878b0f0e2ae46f0869b0e6617648348a5c81eb363c1888717134203d40678609082e065c0e0823922b607d401f907b0506334c7d441978caa0adc16181cd06220c7c164880f102220544098f931f1e1ff441c87e30f0e2ae452e8a8f161622fc36a816b172633147c2873d053e02d412d813d01da098c315862d020e1eec0cb828d0d361c1c2d2892921b9065e43d8b0b15721b5439f84a5095e051c0cc81970b4a034486e85f107c62442737ca8f0c522c22732ce4901a23a0272ec69b16122ae46f0cb0b1f0229726e1c6d522d933a63fe8f8f0e222c2c40286d50407080c39e4b93901e0c7c52e8b931615222e326864919d11e0e3c1888a9b7f17a48344da78b521c326d1c3d50c8e175a6d0c0b71d01364e45987ed22c9339e7c980b719ce12c409049a1856e2682396c72d1f6646aa6c7c0f5161926ae7d99008934326ac4d04d678e721a6c38349ab819e340a4d0ccc913560b0c627880f15722c3c5478a5d1992033c09a87f102d60fcc05789a099331aec64c49ab93562c3c06782c304ae0c3c66482c9101e20543f887ab0fc62c245858ab9151e29740b585ab033606640a38d67026a341e68380d29acf022406881f30366082a6a6c1bd0c4a08423cfc2570f3d35263208d2a9a7b1d4c7fa4c4f916629da4d7c6070e6d26ae06789ab026a198c58749ab81ea2c343a98b0e9343084c68280f98c421b2c65740f5819e340c18180f9063e0d1c4078f8f056e0b0c6278f930e3e1cec3b48275019e095c07a47b98a0a10ec4d040f59d323adc70280eb009600ac07a87b10f7226ac600908921d926ae3dc88bf020e474489a80b1135626bc3b84c4f81f2313c181831f068e203c7c782b716162ae489a8d6699a70cec09a4c4f86060c7c1a3880f1f1e20447cc82b71a7a1ff4161841d14ba105c55c8cd3151e2c2c0b586d5061e16f414d8af504b630c6146901b08c92e4e36a8d0481f3033c5c982c30e3e09d407c876f1862096418782570382471415b8b0f0e320cf417d826b1a9a04d2618c5c71e66381479683bf185a2dfc2d58c2e97272e4c20b8cd297270b0c5c981c104722c3c32290fb067a363c8864b93819e1c7c13a80f9056e0b0c1818cc9068620543f18d9317b630c46018b93189e01bc0b58d489b27033c09a82b705860fcc66480af1572190465786cb06060d0c4078a5d1a0a2a3a6c7d0d91fa1362623484829af70dd41f04d6f9f22047a6b5c4bd099a0fda6b3c8ab148109a613490b499df05146774d61a30640348e84d51815e08b26a6c50f067a1dbc8b886c90c9a087c82386f89a9316bc0cd4d3d8d361c9458584a51cae2ae269cc71d038a0bea673c10f1f261fc46738804998b13f46624d31882e2ba2444c88904191e363c680d497af179c0da81d68feb1fd41094b5196a22f5a695c50b0e9d349e7dc87c699ff031c67f4d2186863e5408f4d058ffa1fc40b58d049a3b2a3c05b8a40833b01bc2d7819c9a2f12940908a4084070b6c101829a9a230c9c0904d0b9f321c9a062c0c90189342608b82691f5122ee05b83271175341e05783f29a0b3e1416d820a9a0722ac09a4d01914e11925a8c0b716a133fe0618024910f221c02e83f299fb142c3a64cf784d61a62678c3d50bad33be134802499d30c3c7d48fc304d61502673c20b05220472654c6ed19511e363c6881681f32c3c552841d01f133561148cd50459338e161824e967b0c7418c8b3c99b700fc8484cc98636332266cc05d21b1335602e882299a70b244088ae91f32218453b4ccf836607ea665c4e515d1332618c8bb6998b02dc0904cbf97b202dc5a94cb78a52149437c47cf90fa1f3a5fcc30f196d2dde349854081f303e43b78ff505862efc5bb8257026a0adc3648bf9225232e60b58ef697ff0b6c10640f98ede03e25c4c085039503e618182c910223e647fa82c30756095c15b8e051d6e3a64796802b01f2326c2098c3717122ff45e685ab02d63ccc6f08ef681f303ac5eb8c4b17fe)))) (q (q (q (ReplayFast.packedGroup 6 0x17f44d550e5822a077a620c6ab188137be1908deea16f142c2a08ca90c961d42826c0a303e51a5e34b844304e504360868a5c9f8f0c4c309917b1f7d3e5e36a90e4821b0b1408682169cdf08cc0bc833519a534c612e827e9a3b08cc0bc83351fa1345e2b882f0821b22ac08642718e3609c417d401d803a003c0534b5586ea0f02091cf931f1e3582086ca5d161e002468b8313021a02d45528a8f148234745aa8ce9198a2c247c982490c12203c0918acb090f0bfc86f412396162a943b082b9230a1ccc55c9101097a12ec276825d0a62048c4448aff090e100473f4d17821a2c3c547919716aa2c345858a41198a33a43e18b091f32214420b8cca821b043452e4c8184ba3202086cb0f151e04ac56582bd045202d4552871105fe0d244078f8f15722c2c12e86d5040612cc8aa41098aa240548274003821a000c0844d0b8e2e13b421d835708fd339e12e91a490e721cc2f94cc1880a44fa65ec57702e9320638886d50405315e2ec865c90171b544054009819e1ec4004813498371b5c7dd42319f263e3c8a99183015e08c23d6c7ad05912f6e1b5836f22b63202118c62104610026455800890170c9412e810f09fa254c79b880b118602bc0d988012236089a5dbc5d90d361ce2454c69b0d561cd42768af491131a3437a47f38bb24612004c009019e1ec409a45ed867217b23d8c2c514b90b76359850b18ad093634f86a90a45084e2c485408013002453b41a38d36084a004c12b034600245478acb01ee0c6c0da80b5154a0c14587871102da2ae412e8223101e3e3c40284b3161e44048aa416d857a297207bc7530cc50026095811b016a033c12a824d14ba24944948aa5151e2b2c18281b5063622cc407881110260fcc3f887fd0f0e02bc108820b0c4232bc3658b0b05ba023c04582bd157209740b68fbb0c8a03ac3b880090f62427c07b81070fcf12348174645997a33043bd42dd86361eb4459424d816a2a940958305151e2c3c5658e6f036a09343888349101e1fc44448211157202bc83f424d86360ca460d4229a16e2edc1928bda839f05e47e341a3961a073c52e81a3045229dc56588191a6108a653b8229237a29dc114832f049a0ae455c8a41161e0cac27e80b5154a0c1c0878b0b2202202c88c81b30c8908a68428a41151e0c9c0da80b5154a0c1c087870f161e33143e1877b04ba0ae455c41a3816a2a9453b81cf1482297458485e703461f9c55c832305ba29740e781a30fe60cf405a8aa514821f9c55c825d064629dc58485e7060e043c387823b16161a9c39188af0ffa20140d9910d0ca208a23f9c0cf026a2c245878a4103461f9c55c8a770bce02d4552830704760cbc0238fe722a222bc26784c10e3a351c63b86171152158c22f8af48fcf29dc58487e7161e0ae444c47e78bce02d4552832b05720b765658c5d1615068e53b8b090bce02d455283071482043c49489250e1e2a3c68e81b5064e342c56582b91572097467382dd0ef61f9c0d188af0f921fcc0a6814b0116345c08e8d4d04161ca407d91c29a1740a47cb8811094a342a0e7c1cf161908a68e08228839f04ac52e80b50e1e2a9453b8acb060e2c2c35382c910221fe47cc8851209a12b415e8ab904ba0c640e7827ea3931b2c84e51c7887e10f41394223863222ca042c2230109470e35090d2a3831b2c88d51bf84da0bea0b3c55f02cd46f63ad8ff48427051c13f420f84260b5410748b7916e2c228ddc1b30ef546e628290b2a36346c47dd51b3832209fa683c0891a0d35861958d60a2a30c1c7f38d6f115e2bfc64d8c7715d2077c57a4c9d8646327288bc04322a10a7608184fb053a445c08f4e7d9de6060c73e51a586863ed413f5197816a2a928c6c55b0d8145ee0fc81f522f300fc8af5171803e004405350e5a1ca203a8b7c30103ad400e19d9002995719246554ea78daa3a9a8b6c411073e10ca8b2d18d059102d616080b4a2c71d5c7fa515b8042004c052515989fa0cac08f515786221aec2768738a2a70cac8e8514d873e43ca8a5c621015e08aa29bc5370a5e1be289ec43b06fb0df47fd48a98ac2185a401c803115144d62ca86f8a25f050c0a08228a25b159430b48978fde225a7f3cf8f1fce1c44191810f1f263e3c8e88295015e20140d9822c852b0c9427e8953052a047a88ccb0f1e6e2902880cb0b15721b545875023845a089c2c8882283cb13ac8114085810a079287fc147232d43f622184d6a1f71b2c24350f980b20e721efc83910820f7c25a8454993f099c64f50f7812617bc0ec50ed816e3cda873c4ef0c0e1ce2872cf8f12a5222619487f11111437e18f8348a1a705bc0b6877c84070c847c787fd0406201284bc5a90cc131861848c61212e325a85dc5930de942de1908329180542be2ca86f48eef1ddc03b4b55864e0ca45aa508586664212852cb8905f5424626784c108c142163ad8d48a0f7143c7d950738dae10dc44ac4fb112941b60e0823303e94186842800b20f940468088ed1215e37ea808d01103260654762505f8e0e11443854c9389fa324a439c87d10e526ae38b86c9015a143c2c689aa9b870c846e150379c0a3bdc0c78edaa023379c0c88dec87270e4c128804103e535062d58d40a01b164432950018a161d3c3a6864719513ff618786b90c1e1cca7f7c7610c121a123e3c16b0f8d3f9e31091829fb3) (ReplayFast.packedGroup 6 0x11e623c835696c7137c2f84819a02220645bc4a19887643141fc847e93bb0b2480888151f72277250bd01b0516119240cd01113ba39745cb8b8b10322d8a506c83d0a2d06967318e731cbe39d46ea81a51cf2015c11249e9915a0e7c301c6031432126c50248ad8a2222b42488497142d27964f48497141a27944308a1aa28b0c0c8a251198b5e1c325cbce5d172d3ede2de83031f6d442e27b831d07e942367918df9076e3c52603cc07182a1254605508b864e0b32603c49b092e301a632cc6918ca20127c2c093234530d61908f8496c3218c3c782c896bf2d7c5b0849916c52de65bc849b16e5277e26f84dd09b630d24eec9dd0922277a805c31d02423e467c980f49f0313342084a27907a1462508c5ef19151e363c682c893d3289c508886113d13976248849b16f911d627984749ac33e3c7c981c1046e0cd46b047b99f1e1ee21a6c31f069a42226aac4ed0a16402c3988feb20820b7c325874e99fb0d3464447f389861fcc0034ccf89da410439a464f8302193c1154cbfa0ae16148454c41825e00244e74bf782f2030411342a385f60a8c1134bf1866633f25c9c5690d812d465a88c4117ed2d463538bf084430884156421f83c62e4c2a04065863246c2004c0cf16a204d4004818d043e0194056833f1f22063477b90371c0a2ffc0c98f3296a301941998009031a333c5ff80650a1640cc10f833302560aec004818d1fea397420281a516a2460465f4ccf843e0aec0048065066606347fa8e5d206d2ffe2af8f80843f00240c68065019e0d6c10f825696ef3ecc5bb84d69727017c01080cc843f087c09a48b7904e15a4846421f815a087c1f948a99c72373c0c98e4084e71a54139429d86460a723e3c16b17fe3e12345c10f148108a6276845e820b3e944584065961e02d45528229019e04d44558229199e02d458482c7001208a40678ccf04ae38140378065066e44fc75b828f02362b2c74c831f05fe0d24075880f020a3e3c84f882b151e18a45c98f3b072e1a2a114c8b7061604ac1148b0900120aec5858a41157216ac4548c9284532c2445b8229065e08d46aa8d5902560aec5868a4122a22ae2114cb09057608a40958009151e2ae43e38a40998b0ca466248b7a32e333c45b80b5019e0d0412c8b09001229dc0a48edb1b66460458548b7916e465a5f8c6a517e122de5658ccf14ee002405a8149116e0c34880835b1db522de0048b0b116e2c32880cddd22ea1cca667c18d2201196e1048ef6837b0bfc0de8cce85030bfc14042618aee15f432d41718272442c0b842039f1e1c44130820280c70e9c0314e5785fe0d22640cf8f190212cc72b50599bf237ec1d98df6a09b164c82c5003886e0dd422a4c0386460cac6014c5d836a0c143bd4729860e1ca23d8c50522d909e61d2848283af1fa43bd827903ad00260048a5c8aa70c4c2a940098f62033c0048134837b05a4086c25d06320e8c8d7829a8013002408681bd038208cc80147cf82ae41320f0cf95074506f652e87b1019e04d400481e106262c3438787b115962a3c18d80b5154a0bf40e69029101e20443fc8f99223219545858c5d0d4e214425684e5037a0af455c41bd863609746738805050215440de80370be61f3c8275119801204343d881e106261dbc05682df198107863d880cf026a440408680090f62078488c8753161246945748b0b159602d45528a8f05fe0c6c1a488150f56249c494892512560af43158ab907e602bc06980d501120244046806705fe0c6c1a4880f0fe202bc6a688150f1646f42ec86610b3616a40d8877702ae03a467f51bd815e0bfc18d81f903ee06cc0a381570416339c67f86a90d3e03a486951a5a2322a3c7df869b0c262b2c05a8aa505fe0c6c1a488150f560af455c8ce7028e341c0fb511995962a3c05a8aa505fe0c6c1a488111f322c3488c8ccb10a22c2a88cc4170edd44063d880cf026a043487fc0ad1f770cfc6604ccf8692204c3c38ce721fe1c1a345c40f1e41116e2b2861483c31ec406781e1026908460a38cce83c7007c00c80cc83c3446400482490f62043405a892512522a945478acb16120c6c17f83431022205440987f90f561e1c15e8ab904ba07845748b0b07e602bc06980d501120244046806703c62bd4355828101e21ddc2d484990e19078e552833f15720fcc057850f022a1c6427682110e72078c17d91c708970fec26b421189da26ac17f831b0686204c3c3880f0ffa1fc4494892512560cfc38c81151f861a6c3958ce7028e07ec0d981c5042241043108caf0d961bac7dd870915fe03fc249877683c32a9455c825d15960bfc547831b0686204c3c388110ff2203c3f88929124a143c19f811b022a1c647df869b1616339c140803707e602bc6a681e115ea03c422586cb0d9e32bc310820f042206cc0dd845b05f5112e078869104ba1ff418d8fbb05361c243838057020e05bc225859f0f7e1a2c40341e189de3efc30981e08b3b189c2ce865e8d231b5c246870888b71a4486985430d89078688081e1079e13bc26b845b1fc1446e2fe860f195126ae19f8719022a3f0c4d58feaa2331ec40678135001209243d8810d016a2a945478acb161a2c24181831b0692203c40887f11f3231dc64d8af515d20af455c876f09d60c84287833f022a1c64056862107e602bc10881b305f644068e391069357)) (q (ReplayFast.packedGroup 6 0x44bc0414961860a2582758c4fd23411b8e38086e29d5f0d8c87a44778dae11da103c4df040d39f6573848915c939e61928bb284e3045c1384ce389ea338c28a4bbb863e0c6c18c8bba9cef0c24392407d884a01f2739c86114d938fe0a091329b7736ec51e4dfb9f22454a68bcf8f1c45344605b908a93b313d427b89d8996f14142084c49816e3442606c50508fd2e662628f808f831f0428b4b738b2e1502335c31d116501f6624866b00f927a678483b11e2d22b610c90bf0429072e2a081c51fb101f60e580e90a22345c095807c834b28240ad418389ea40ea03ec1cb0a2203a43b4860903061434187807d082212fc3418e47051607d4174913e82b738246068e1680fb072c28880e90ed2182420e8183082e1a0c33e88ab115a285c1878275058644fc17481f503f2056c12880a700fa38fc60389e9034a2e641648817107a145c27a8b7300de2b8a1d7cdfb1bea0ebc6fb41cb839639cc0748511196d39ce33b9156839719dc0e54e6389ea1cfa723c3110e71283650688c68eff1dfc28b4ce3a18e215a4fec4f522a927de83f918a915b41fc7f9472d89ea0c7c180903a83970d7c4558ce30cd60d7c16188ab0306105c0748655083a19f428887690622420c0548a170a1a04544fe81412252459c20884cd097e0f541eb847d0e721cb40e589f7180e19d445649f79bc242344fb49fd815227f435c828b071640445028e3e9c8b13d4720c31f207527f6188850d0e7212fc2088275227e0b9c14688a71c7e27a44fe81a500fe03445cc4e3f84563c9c6fc8f071e4639dc77783bd0412064c5b24b999bda377c6eb8df50272014c8a4464f96c214620e5c64f03962e62624c511189130ae09f8c2a9c770c7c6474e1189be275268bcc3d196f04ac3b44b7186562dc264fc4dd139131261af81349733045464f4183830603a42888b98987b18248ab4b9986be19dc8ab876883070d7c0c14b739732126c5c34183882e060a142c4f50a2d060e3418511026a14448418285061e04540928fc3142e032c28680e9083a0b0c15b81830cfa10045b98c070592205c41e851709ea22b45ba91b719fe056c8088a0496e71464431878f16e528265048f4707623d525b9cdf91dde423479182c903262dca615c14303e9308e5048e09181b0ebc7084a09876e0ef47a049f793ee2822604c4dd09b630325e4c4dd09b62f225c4c30321bd2de62ec804696eb110c8024a0b863622ca501c7bd020d27f67208e451c76373c68b8e46850b0b0c142440395aa126c5764287950e126c5494285882e1074200867d0cee100c34180e90a22280c38b83110ec2406450b8135019604941438c07056e0b2440b883d0a2e13d4456847f090612f422086f50e7214bc14290a4850f02bc28c88630f1e0a1c164908d13f9280e2888a02850f146442e87ab050e03540378a6f0a3221743d580d500de3e1456a4a0594aa126c5304a0385821da24fbc9f7140a280c50584e1235119d616484f50ce92d7e2ae8390969f04847ca88b296970c0453d4b49863e411250dc3192289285e26e84db15c9279636a8ab693bb27742488497169127765a58489169d22b64568491092e30f2456cc490912311a416c31123561ce23c0c4f50f01206614889688f1b04fc0a081b08f070e3c008854081d30b0c074428989be298a074c4250eb614440748134819b137c26e8aee801b003400580cc81d303a41f94287a346295c0498a4a81d31a0c33e867701d21d4c3ad8641195e22ac06390790802107420b850b0e761954144901b04ea417415b8cb7081207dc40c82868513190465788ab018e41e419f850b0e321cec32a80af022a119415b8a17050a0a2434d82fb105a417429b8b8903ee02243c1848f202227745ba47838f1a1e0c604849118151e0e7d587828f1b137c26e8c228f073e8c3c1903b09e630aa3c1cfa322891a4e26f84db15f503a621280e88d130c0c582862f89222c5a132c491092e2bca076c563071503a63ad80e901d9089627b8ff881db0fcc81840e987f610043a984170cfa19dc341841d0eb6190432a90190586144409a8caf0d96032c05789df0e7603a404480a920fa0c3c0ad804103ea0adc177828d0d3620b460382c9101e204440a8f990f562de42f880d3092a286a074c511026a32bc06580c720f21c64278850b09ae1a4c7d9833f023602bc4ef873b01da0c3c0fb81f91f8609440ae815b038a1ffc65486bf19fe2ddc07484430ade20b460388ad05921e3440b822504ca20f428b84f3020e1eec84f8fe9105631cc1ce8f0481db144409a8caf0196031c83c8719067e1cec13a80ed050e301c80882c916be20447cc8a5710c2298a143ce3f1e4e3c947678f23006615c42e5855103a618bc3c1815281db032c12889df105a301c148912901da0b247d289e481db046c057827505160adc14382c90f1a1ffc0d98b89101e205c29b883d08d6145c25884b3044a03b4402831b06323e8c24d8bb8844b3a5c73e8f0f1e5e064c11240ed81da0992148c301060629f2132ceab1d66345c75840ed8d1203b408387bb1fd2099463982911dd520b67938f071d5e3c947918f150ae2172c02c83af073220b431747c18f82047a0eec4f703ba047a72fc9b91cbb024c51d4cb599521d42143c28719692e5e17782e105192e2e80888e096f33e8c5438a551a0a2ac2390c6a50e41) (ReplayFast.packedGroup 6 0x36c46b28d8d03da01a203cc55f00aa01e40f4817d0d02415c2e085870b4215bc06f83650b96067c6b68d5f1a3235c42a68139055e1a1c874419f8d021c5c38c85a3033e36722d1c55f0d0205f42e0856f0b46169e8eb8c728b471c5c38c87651b9516860028d691b2236bc6e2854f055e20a47f4803919a114865c38b810c522d92204c1e918d501e62af839502fa132426084cf18de435c03c8c7f0b82161c22f8c7508fa320c0f6c44d0e0211b461d40798abe015638d871721221afa002c3ab000a015480d912e80ab01541d5817d0b8e01e4206805502fa0eac2e380050cfa261a03cc17d09a6130403c88a70ce60fda03cc2f705ca182c34081f880ab01540028c791afa0ed44c54055800a01541db913280ab45446384005800a015485d8d8b1ac605f41d586692036445c1458da5099e1a6c88440559b160eac1df840900f201542d681931abe0db41ca817d0e3a134c17c84c9098204fc02188a70ad6445c890901b0cd207345b9904d04ea163c1ec84491a2a45b46978d29104e43c4696887f0d0e07b203ccd5f00f2036e37f88751b2901e6264836d027e130438e84d305f215ac8268d9680ab0e540be813f1abe229c2b59121203607345b9856f0b1e0f642908d91224215bc2b5817d00f216cc89f865501b601546c64079a0360f640be88a7039a21c4437887b0fae1c4c03c85cb0cae17ca03cc079195914868b68d290b96195c439913e8813362c1ca8d5f02fa445c1458a1e800b362c85d83ab02fa31e463788a7203600142d385450b42168c63d860b1729001643e85211b1631bc890858f18fa13241b6813f09821c7426982f90ad641346418b7318c60eac33484490ade05f488b8275114e42ec63c82f705ca1c6403c84091eaa07e443c887f10f644b43eb889d10e200142d786b1051631fa002c00502ea16cc36a895c90fb04fc6c58c6f0ad62dcc63181392242163c63e84c906da130438e84d305f24134641856f02fa0eac453804305ee0b9403c84091eaa07e463d887d0b961fdc343882718fd3d56890858f18fa406c1ec817d114e07342b590bb18f20bdc1728079081207e463d912d21e1362e7aa8d8a8a471a0c643417782721a1c14b85230fc205da6c5cd8b217704fc2af82129b17362c63c4f55877a0ee463a4cb1880232c25b9c71d0e360db45b941a189be3d5206dc71d0e2e036c6a3417d834205f20d4c71b0e321654379417d835234540be81a918d5414e38d87192175412e382904a998735b43828d5e9727360c37f8d8482fb45d40d4817d077e34fa50fc5450a8e36c403c8d8282fb06340d4917502fa15dc0268d370a9221d46a790530b6e1c1469f48758e361c5c5c9417da2ea06a40c6871d09a61c6c17c84c909821c5c09f836b0ad621d450f904d1aa605f45c98d4e943f013469d911f1986287c69f487590ea1e64026911319852e4e1458b92a2eb06b40d48d42a1c31b4c6e64987930e361a730ce612009435e33e8c8684271c7438d836d042507a633d81e8a15b438486b505390ea1e6485643db87b6414a656c401195945b668c8d1b00f234920f4c71d0e2e07a28a8c3b318e944b638e87170caa195c63d81e983d244b28a4c3ff18f942b61de90ac9b170eec6c5513f8a8a195c2d95133877e35e24c5cd8b076e31d24c3cd750762321a4c1c98b13061b4c4c3512fa25e31d46bc83b11abd44be8978c6f076a356a897c3ad077631c2890c71d0e3604fc1b5856b0a811d9628f8764944b15d42bb8d1a942715242a38d6c840f17941034a0f942628942f78a0e942717a42f38a12a1eb0184872c3f92189146e18f84df0a35431e3148c8ea11702dc84550bf863a13dc81d508d8612179c103488b8e32222a845c4f709be0fd265ac3351969227e1e7889ea0f300bc2a7837aa0df00dc2aa8152a0ab0a2c8bc5019a032415470a4f5f9ee2389c1da8f5ea0ab3d141dd8f56a033406470d83b11e9540661d683b51c1d128623784a0a00b160c8374ff98af61dca1ced0510739283627a8a0d22a93fbe6fa83ad1bed3f6627b85171cda254a7c8c4cd097e117a7c1cf911f053ee627a877e9f233db42268f529f0b0c343994c5985fe179c62c4f8189ce3e6a7aac4f50606390228dc3032072146a797d0550be1384618185e7224222ca64fc65d068b1e2c42e42dd85ba271426d89cb1c221c5c64f8345022a274c0ef8f2713992dde1e7850f022a1c5c6aa80ad0d9218342fd864b16ed0d1616e89c513720c747088c9f0826271c1a28fbf137a22cc40b883d0a32126c4e9434585ba271464f8413138e26e418e84db1396384435d89c113a60bfc1a242dd89b6272c46588cf1c22327c26c830d1e4a3cbc4eb8757230a0b7439a4f2f89b6272c7aa86cb23723cba7aacf2f1c22136c4e58c9f0e2e3d544a990e513713d564e98c9f118e20f420989c7093614627a0c30d0ec226ba797c9d3139a1b4c64f84a5082e27447978c8912a63d02797c9d309223cba1a2c34509363d1e51388169e8326fc45589b89e5f39b428c434d85fe0d321e8c5fb07a13c9e5b08f509e4b183435b87389e130cac84449f789e6124428a405d80ba27da4f4c3290f01058e4f483bd076e3c120b0c16102c6002c29288229d67092c7f742a1809e0a82449c1c91125332e26f8cca81cb00dc07242f585ea011c2ec82e303f11e8e19587a28107))) (q (q (ReplayFast.packedGroup 6 0x2206181904483c30bfc0f08c9c90ff23a4846893e90fb137c43dc303217d21e626f887586061b0a41dc83b10b919de19e867690e71a9c3658f2e904f03a46a4442b9272209c43a89231ea221644318f990f1e10ac439893f060621441d188f7056e23f2215c4d909be207c49f842b0c0e2f6c3a983131fd521d628391b690e71d4c41383410a22198c21281348f8304543e048719f263272413c50b0c821074450815b1319207e26e89128f831c6483d47658d563ec2371c3130c121cca363c3131ed51ac6276869d8ec218248c246778c8608b231fc6090c7d19be7d2896884530dac1b886bb0451182e35291448be71db400445b784ba1b5c14e45b18a1211fa2d3c36b06e213b423045a3863e1e022d0c8591f3231da2b7c92b0ad3106c2b4456b846a3f7a2b4c15b1219153e2a7899d0bde25b22a7c5e50bce25aa2a4cf191d9a074c71e445b865e416a204c32f1fa1056e1b5836d02b60f6c204845a8a47289c45c44d39e0e0ec478a445b8a560dac1b6815b08b60f6a204c67d20310f6e50483b5077e0eec7a1415b8812134c33e83db02b5134e1b5836d20310f6e1b6836b07b612861d683b31c15056e1b6836b02b51026204836b06da308c70b852b08b714cc1d585be881314ac29983ab06da10241d683b90b7e384a204c36b1bea0eac295853306d638241b68e070766382c0d785c287b7381c1d7c3b91c250dee28781150e323ecc26c812d025624ac48282f996c227da178c4f706461f02159c13b027a1dea150c0b71d05086e193908a82ab091c0aa81f68433268c24889a484030eac2ac8fce80e3034403841ed82c60eba0f4c3090bce137c393419f8ac21cac847417d82fa2c942d48b2682fb16b42d78b5682cb05945c88c4b0b5a30ba0b2c165171e16a45bf41658b5616bc61640df80760dea03cc59310d500160be8005222e0a2c03c40db88de33d203cc0050ad6130426784630086407a02ac0430ad6407a01ac47f0ded001606d803500f200140be80df1ab635f41b1854f0abe01546638d83040220740b28d870cfa17020b2c56f0b0a161c2c58d811b0a346c2e5868702721dca06fc0df2176036c6d686830811037e85d8d4301b701e406d80df1ab60ffc6b440df81b6037c8a4807918e1037e06d807901be360401780791a76086c68d8a25032601e400280551b0607b46bc40df81b605f402a83ff1b82037c32a84091b8d037e0b28d290aee037a0b2c469055637142b980df85e2364206dc0df0ae200d432b85cb000a067c438886f1fd21f5c440805502ca036c6378c7f0402316a0b2c17d103e459a06dc0551fd2001406d87131a3234b41008cba81b700d402a85710b9605f465881650272064c0268175051e036c2b885cb20a615140f4868712b243720f4c4011965036e7f480350a8a001406d887520a635c46e4836320f21a7486e419f806a151400285b110ea00d400280db033e1c146cb85951a3e323463a419f98fe372464685951a59036e38180da81bf15c401a86570a8a01e40028d5b18e2037c7f48871191a16c468d859510ea2e4a06fc00502fa037c64a90551b06080466341658802328a01ac079006a35fc0f48d3a806b42ec0cf83ff006a07a46b28daf0ae231ec01781651aca00146c681ed00aa36c20f6d0b91fb6412a0b2c1e902fa31ec01780050e3a1c6c09f81931a4a165c23488b7051e0aac6768db100d2363423886e2806b05f417b82ed006a0a8468a819303d900d669b80350a920db4002871d09a60be426484c1027e352c6a385710aca16dc8268d5322c2036a01ac00502fa21c47f48d4702ca324401a82b307b2086433b8d5885433ffc8b342198e3a1c5c22d41e78652137c3c040df806a0f6a03cc055043215d406f85a1000a284c03c8cc30a4616da03cc5a1099e130422f821901be01e41ca800502fa0a840f3844d18fd086603c8d6301be16841ca800502fa4244666844f03cf0f345bd40df8e361c5c0f3821900f2037c6b18c790b4200146d2844d18e6208442684a119d5086603c80df0b42001402a8da50e02168c6d440df8b420e5438d84c90e32133c06f87050e06015463f8dc90326226c69640558ad2015206fc5750b42001406f8c6f0326346469b821b03d235a46b282190a4721bc828911119c9037e38d871701be079e2b4828b21221b1a06fc0790b420e541e680050982133c22f80df03d2079a06fc5a1099e130422f8079072a0f3400280df03cf17cc6a740df8b4215d406f8db10b4e31ea06fc5a1099e130422f8079072a0f342ba860b03ce037c63f41e7800a134c2608717089a30a429185e70bca2e9c0f38c208a47113417885228c17168426784c108be01e41ca83cd000a086c3058c7d18fe44b422685238a463092305c4cf0982117c2ba80050c1622b46e0460b800a17ce2268c26843719bc10d45958e361c642ca82ab0de9168e6b18ccd0402207482885a30b2a41c469145a38e361c6437986f508d60aac8028d228b43168469f86831b3916866ce84098e2e1c643b241e783ce0fda10dc71d0e32086c80641ed881231ea0cfcd9f03d2350a06fc1931a5901e62af807901be015426784c108be13241ca86cb08fa34dc69f81ed1a9d037e2af80790e3a1c6c2648719027e354c2c386f3236e150203cc55f02fa07a434085c10b0e015403c84cf0982117c264839508fa) (ReplayFast.packedGroup 6 0x13242678d9d08fa11b417989930a82162c2b48d32873b0e743e5407580ea0bce02f8d871b3a0ed4643407581b636b438c82f308d601d469981a703522e1c8708b8280eb036c6d684670026036c6d680751b8e1614179846b00be361c0028d0d0e3a1c6c38b871912ae2e145c390a90a82372c2a1855d1aea14cc3ec90cf051e1b7c37e8dcc80eb036c6d6805f1b0e13046ac852100e9130606d84671b590bce02f82f3098114860ff87190d021482299c03b1fd2405406f86af02a1130606d8dad16fa119e0d78d5881b7036c02f8d871b3a373423683b3099e132423e8ad881b70014686846700be361c6ce83b30e32165469984c10dee0a3c06d8e608983017c179c4c9099e11fa02fc0051a1a017c1798dad08cf065464342f380be335c0c685331b9a001468682e509820bcc26785892152372c146827b0a7235d423384531b3a1c045f945398026335c0028d0d1b9609ec17982e5051a1c7438d84c1099e15742a08d9d08c611444be405f9b3a14cc6e684c905da0bcc267805f1aea33d4240847100c234cc158829717f60eec643405f8a66017c2cb85891b9a36b46998cf508e20a5c8508cd680bf14cc6e680051a1a1324267805f1b5a152c29c916110de1f5c67a8481214e0184699453980be36b41df8c8680bf14cc38e871b0992133c2ae805f09020ea2299c71b0e32164c67a85391b5a165429986f31a6611ac02b853d0ade0af403d456f851e36740028d0d1aea155c7578cd68ad3063c643453d802614e46d68d9d0b261c7438d8c87077635d42ae8ba3082e1e0a29ccc8719ea36740028d0d005a065402583bf00ee1e4c3eb859520a634cc1478cbc8a671c6c38c8f788a571494379442ba0523e54662417382e607d2208c3a521e50dc60a481d886df004c2b2866c82e7004c0b983c686db29dc2f48b0884330b2c1a3415b863a0772009c15b121a15a410c8013083e04d2114c1370aae00ec3be42198ade0db410c851106de045420889451272146c49f871709da3ecc2848923069a08a447b436d92720db41b884910b62248a10cc12d125608641b683710b61086610c864f0823004c482440989be22021bdc1c1046e08b21b7c92b00260dec21580ad0f820d76276876e843f140c3a44013825e004a011c8570a31004e0098938804313d4644401380261b2c1bd836d06be0aec30e84830ca5006e19490c68027008c00d80130042087c1ae82c51c7d0d7610f82c506f60d741f280af038208d4095881f061614cc295801b0b82208c1b784090e320ab44988d4111c51026299836d0a7a0dc460686f286df14cc29585c1221a0dbc204894d1e6e26d2204c5ab1e610dbe4af8f37128d087e1ad812b06f60d7443f88ef081214cc29c853d0a560dec1ae887f043e0db41b7865b082232dc379441186f60db41b787450821196e740865b1e7521fe19782351fa1102640f835d0a6614ac2048245046a170443f895512f216ac1b08f7c90ff14cc295835d081208d41bd85390a7a04ac10f83611d223e1c1048f0288130d741bd85390a6614ac29e812b0812087c446887f1cfd22361bd835d081223ba43fcef504123ce240fc35f025e0d740958569125610ac1bd836d06e2207c1f280af0576237c4a28f37181a194a40fc35d0256092c29c85330a5614f446788ef043e368446f46bf8eae40ca2a7c6d31fb10dae0c3818f032a3bfa1aec35d0ad224ac1b7836b025e0b14095915b0d7e136426f881f1272237c471893f1e823f8449885d90a9e16ac003866106563ecc44685051f1e422449146bf825e233c48986bf0ad224ac43f88fd126121fe2b4892b09ee145c42b8f930d7e0b1466288ef10fe0904498487f9f26454c057837b0a66006c11582bb10451afe09586550ad224ac43f86bf0a9f0dec2a789448d7f15a4495812f0256195443f915b058a0dbc1b584f50a2e21743c588e3127223a483485d91fc21afa10cc219092e12244d3487f91be24c427b887e8e97214424887848c3b0ccc3a54617818208aa2a7c75722ed0d7638b87190ad218740ad892b06ba104c4b389991142266a1aec7170c3a14e429586170a9e351c1ae8dbc8c3b107420b815b0e2e26644b385390a5618744c885ef1139228627a908d132d22766a386831b7918563c2872685ef0bdc30a46538ca6260c4db86df134d0dee2b7862111420dec40f8e3b120a0dec450862111390dee47e837a913b04ac44e49138256237a47ec42b128922de1928c8e915b052471848a1882e0dea06ec0dd01b20f1a35fc9310bd2244a2a7c54f136625bc2f4899e8cb3327c28c465393061b5436b89a88c2b00140fa45a78656338a1bdc5390a66056c2b485a706f6194c486841f1a050dee2b485a7080a185409a833f208e24e41bd89228c2b056c20f890c8b4f056c2d384131219169e32c86150b4e246a30ac35f0cb2246c2b4892b127214e4295861506da0dc435f84bb126224fc48985e51eda124423f89228d7f0dac1b884608cb3228445b85691256207c22484f10f8222b442e878b1272125c295853d0d7e14e430a836b126224fc48985e50cb122de095812f11421d5c2b4892b080a194449c88df119e23bc24b80b71d0d22b628c8517092e13dc4a748a18c4225140958569113a24aa22dc23508b5227640f8c8f0656237a32cc6211f063da432c87430dfe01a244dc3031935)) (q (ReplayFast.packedGroup 6 0x25044968935129e23e42d58c928beb033c1a085350a5a050409f85f511aa09541ac85c1171517d628f84e90a7614b418885f51fd5235609689650a3e3fd44a68349101e3e3c4a08935129e05040a289530d961b5447c833505610cb60a1813f061a07cc196487391ae25cc43988d491af13dc46b887311a625d246bc8d711a72d844b14873913a02dc69347c7816e402a360c4fd10ca3222271cf9f195d10a62819192878f203c7c98f8f12e10df649d8935085223e418185350a7e0df448f86f90dae0e8c40788111f263e3c3f887fd1f32327445f88db1282143c111833f195e1b2427188f3078e2d8c4ad44e38c4210a447c831905860c3c47088d300d21f1c4a888eb126224b21bec93b08520df449384df10e6137c49a88f9028a04fc271869b0d4a245c146830f11ce10ec47c8319221223f448744e3860632845b1437d885224ec29a852d028214fc09f84ff1296138c272896f122e243c360843b20ba42cc1be82c320a642a44708c5f03bd252e21488f9126a24ec18c894b0d3645124a5cf810c16245a439c42911f224d449d830311e632844284429927614b429f89350852247c43988db063a0adc36088f3078e252c493914512df138c7c089169297137c337c3030cde2142439c429123e24ec096894b056e249c4a088f309be0c7c1e39144885324ec49a8141028a10a446d812d066e0adc49382b111e6137c2488872885324ec49a82b711e60f1c4b78927057a23841818141028a0d344b489411022204c19c8f990f0e0ac439286cb09ca1c1c48785ab085224b24b7c4df16c625667f289f68b6f12248224359926a0d64296853f0b6e0b0c3604223822a088a2dbc2bd12b225bc2db49138206244a2dbc8db11f2247c16185b711e525664ac835892e3454c8a5918292b314b40a080110a7e04fc15e82c30d8a06c4276843b08c2256486d841706f1256629a853f20ba2564241435986b225be00c81291195252e19b8141028a44121acc35900320af41618935129625bc4b8896511e6252c47c88db0b6e249c48f84f7068e205c41e916b122e13b47cd496f92de25c609888ca92970c7418c894a92df259449d834710223e644799189124d25b626f851492cb0bfc180896480330b0c00c496b8e12259e85582c892bf137c8a242238e320cfc7e14019865a240449a8141027e0af40d88019019e004400f80a50b3623e447388f3124e088c409878712be024c20a890e92bf050409f8e311c7238b4717829704f61c1a4adc8f911e6249c48f85b7129d00660a0813f057a0cb40d8859b019e00640c68535028614fc0a28511026a0b2440788131f1e1e1c47c8e2312821c6419f850f07e60bec18a895b1a161be448f86d709223caa4adc8f30a5a050429f86c5122e1aac7798eb51d2e3ca47008707052e11c424d911492b3141c37a48d38a7614b44ca4359865a2402198c34721561c2a196c2c106b20cc446d8359065e0cb419988d3130225c44c4897b12b20b144ad4959828204fc0b581491d89234e4af8359065a23cc47c812f0e22043c1ac831704ba259c3e18cc512b2234a4b3c359062e3174473495f86b20cbc475465b8c42196a4acc25d021e1c4462e87c3198a04bc465435986b20d7c6ac435986b225624aec141027e38e46e7818f1c6125660a1814505f604bc00c43c792761a9c49a40198022006400f80a5078d255e0a18145061630ac5bc82fa92ab184c1898c2a92a324ec2f388e6929f04b446d494d863a0c7c4a84947a13210a44a2c8e70126243a49fc011003e02942a991708c7f04cc48045f5882a18622ebc2390c7d12fe3b68fea85c317d425f874f0976131c7f582e10bad12fe16f82e91fd612fc2eb49398b2e39a2416c6eb105924c6321875092571aec7cd4595941e278c4f385e513d508b61168595044d248e234887e814f12847034015802a002c053491b82061b5c1918fa09227123483943d1863a473462441c983920f42486c48f0a31241626e831d11fb17bc44648f7a1be315440748ef8ab63fb2474c65107c9238e3d780d481bf037c3a648df89e61f02467c4430901228637586e50991227627b8c48911b0c0c895461d8c421872445c4f506f7136c3c28c7686df07041bd8237044e3f041b781f291030dd41ee482d8a0e1d22411c75506221cd240fc50309d21d3406f874e8c8f192c32384c8809b00b40c7804d23b605d206fc58d1fd6173c29040758aae01d483280de80e3012401480708f83136c28a478389fe07f23bec67d0b8d004e0098cb48e8b004c5bb41cb8026072a38ec01310591bf60098cee8de7004c667468180263552336c0132235194e00990b68c73004c6554637802618da093c013024d18560099000818b004c0624601802633fa2fbc0131115165e0098ca88107004c0414595802619b22b7c0130c7115a600986008a97004c2fb4541802646aa04cc013013114f600990c88a73004c83b453380264102290c013201113260098540804b004c01244c186ca3fe2233c04b01d6280c03a42f3848608aa06dc4df09ea185203ac02d21c500d62648719099e414c01a403980720d7c28f908280bf3174408403980be361c03a8d9d19ae001468680db1aea155c1d68039103a414464380051a1a063c1578d330b2a373206dc01300be361c06d8dad00ea06342ae903f1b9a0014686871d0e36) (ReplayFast.packedGroup 6 0x23861cf85b0800f08dc00348d99242240c49b8d6f069a23ec15b88f491a317944464503919a312447686510a05232e1cf89209143139448848958dae0c8c081889490e704cc481486b882a24423e8c339047d1e36284905c8e8b0c848b9471d8bf605022bfcb5117ea30fc3578c4c83e3016c1d6857f218607c237dc6731f9d1bce27486811fd61cc416f83110ace1bec3e8468187d603b2338c6a50d562f8a336c5190a2e13d427b8b5b092e2d32142c4dd0509037e199830d09de037a323cefb052e3af231cc2e71f8918b619e82371fa118062f288fc82ff09ec3168150800f001c0bf4227800e089a06fc00701bd0d4e003835286ab001c1aa43c7800e0f1a0e4c007039117d600389388b2f001c323456f800e228211fc007047d01e600380788027001c0094569800e1d12109c0070425072e00381ca8a97001c38e4541800e1bca29fc0070d0114f6003866c8a6b001c2fa4533800e18e2093c007024d101e0038406818b001c062452d800e1802290c0070b2d1326003856e86fb001c2b44359800e152a0f5c0070a810266003809883c7001c29e4191800e21aa0a2c0070a65050e00385208283001c2644025800e009209fc05721a1001e003818d1196050409f814303c640420a1c8cb027e001c0a181410cfa40420a1c00711960512003c8cb0a7e04fc470837d02860b0c003918d1e7e3a6476d8eb71e5a007e228803703d5001e470814306fa232c1ac85350a5a050409f8007003e16fc1d58e991db63bdc75b8f2d1c0a00dc02b8cdf0322436c790437d91c2232c3c64143921e232c470835902860c4c47c4143921e0df446588e106b230ac2ec80470286420c7e14143919604fc0a188e106b207cc0448c2b121e0df40a081b10ce2466c3b6876f067a001c4aa80e310e51f363e680e490e7243c1be88d910e62342487c2c511c1242617f8e4486fb232c09f814311c20d641be831303e6255409891708323232c4708359039a04fc7028edb20ce3c4a074c0e90cc5063e76381911dfa063c70e4191832a06446f8490186221b12465c0e7119523f6272888c86d7374c0e98e24830f0dac0c38ec903263b9a447c4f7211918fe26f85e7111d0df61be863e91f30df448048cb86b62404465837c91e71a9c8a24503867a140a0acc15920d9232e00388ca8ef3440c8c587488b0b014403f877883131cac0c4426d84da03ba0f5c0eb03d508762c2821c8def08e47e0436f85761bda145c28b22bd0cd601790ac84ef00bc1dd8276844f045c04c82f482ff0cd40e0822702fe1c5c189836f0132045c8df436f86261c5c19a81c105ea40ac1b748eb96c21452086c2ff021919ee17f867a898f0c846824019898e0062473c323122512861da84a08c2b0cd430a42e18ea60b82467c509119d236e2738ff091af13bc79242f784f641ba172c2e505ed23562ff8ca4917b001467d41d7860a075a40fc13921a50a8e19a82a28fe71414685467b8632339a329c33d19a918de18d8d92839718dc0e54615847a2fda032c2ff00c917d619c86528baf0c2464b45c386122f5a29dc3131355101e19c86148393141c73581c911410f1e28388a10e990d562838353861a0ccc06f428189ba295c1408a5b06a6033c08d82890e2e14440ef82eb05c604d4282835308760a2400384d901be29948cf8c55140a008a06fc75701be1afa1a9c4db14b10a0626e8a5709b60a0452c433b9ea239b4784432d8ea626ba140c289000e1364140830d1e4a29847a888571f263e3c44e8c9d149a29447848a650eae1cd47f586b30bf618e449c428194c23c9c5294245907a3d4211fc755103d088e18986131eb5007e189801e842f0cf417d4203878e25a20f1c5350a5a1702052c25d0501007e3048c2a80230c4c2eb4007800e033c38b80110626007c7e191c512ae0d8412280a4803f033c00f835306aa24fc196401f862e007c0088313028604fc10b833b066e078c101822303f61764496894111d608c627a88bc8447007c1018007019e1db449f420380220c4c0678143027e18240fd8c2b0d0624fa0f1c007131e02d44bf82ff12ee26141a1880f04ba007c4d882030daa26b20c1c0b72215007e00883130e2e007c1998757058a3f0c052c7f311c1007e00883130446085a00cc4cd080e11f2008c0cf0022007c0528018828b050409f90368033033c29a852d028204fc0c1814503c6105c20988ab04aa00642e18b8a83c7051410b41838e2e14ec29681e303060d8418683531f86130c8c2867b0c31060e10b8183067e08c43a98d488463085c06781e31156095210bc007042d060e1188717022a060c19d8fc305fa243c26e89011c8a25020c1c90f11ce060c18089008307240426e85f503062502118c007124d078e00c894512ba2382003c0070c7d05161ad832c800f001c28f80cf127e426446a8145047e04b40f18947129e23ac05b8e2a828b001c28f80cf213223541a0824f08520b244078141028604b40a282c712820cd411888da91ab050409f8019206e23820a2c311028917d618f831b12f5140e281874e828b13a433d8fea800f033c28f893f0a6a14b40a1813f025a17d418981f3000e238411981e3125a24d44a788eb016e106c2df89090b523a2a003c4e90a3e17d418987350d36050c09f80cf127e07ec2ec81f306821c5c0a2818d000e095c17d833d066a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c5734065959227344908065151a28fc27b87c6830724bc5468183147d01962858717022a0194007826981120fcc05787ac80cb2c0c0328ae6814b019c3bb406596c2146424d849715e62a342768313123a2b641348aa30592203c408881510261fe43d5878b0f0e24a42ed859d07e602940578a5b01a60354046809100ce019415e8ab6814b16ac8348bb70e0d019603284c700021ddc3cd80eb049a0292134c4ed04d2455c35d860f0bfa1194231837f087a14b42cb81411732164c65743e38602137404985e9126a258c25783e3107e1e3c3f78930926b0c0442c88630fd21e3c498c1db05aa22ca0edc0930bd2076a497c4dd15cd24b630785fd028124a63658703194e32ba2cfc59f0bc219822edc6250bb61972493cd5102411a561568695226924861128b04923f17a432e486781aa198483480670b521dda214c89d1f26215c27b8962844b0894099822510ce10a4564841503fe04b448e8a3f160e17745734429825a2b242148415160228fc573831d0c01244e32f80f90e0d219e43384210449219e1128ac91602105409688ed0c022b9a112c225026a22ac57f8913123e04d449083030692203c7c7895f10ce2c1c27a851b0e7e1c04581492186362a3248fc1350ede137c87f85ea903f207c14d491988ca11d638c850f113e10fc19f8474922f427c0014913844a2b22223c9cd015223dc724422595fe04ac16084df147e08942234911947e1e8c583490f867a209a485c4df0a2e3f9443049039606279458348fd8b561c322f5cb010bd62c1a47dc309119923de573809314e91e4627b8791113917ae57f801b1519177627e831d0c021394181888d228a0d242f585dd101e3e3c8aa91830af21a1c318c631110a1fda2c2c71b20550a86150858484530a841144177854205da0b8c2a102e11dde1508776849b0a84126481f8542207a018c2a100611dc615087708fef0a843fb48078542201a47ac2a121b91dce15087728eeb0a843ba48ed863a0c6c599470b8b521c2a3d4c0931c860d8472c45d7836a175a3d3c0b701a61e9c3d48f9310723ba4624434386060c6c1a188110e1e38442f381b518b212b40eb463d863606d431e88b291c313743964867867e137c4088f99104e111a393c25d1869111e2238b028bbf0c1c103454d85420c2419584df0a2e323c42b88591f1e3e644a98e770e4e1a1c2bc854d0bbe219a223c85115450a0e7c78282842312cc2588805042209fa007c4ef1f7e0f3c30984d70d1e35ac22e8567203e003c22348dd863e33f246cc76d0aa523367808fe522d5232e18d903a852b0cac388810f1f263e3c14a880490ef377468046c78ea61b1a435c86b195d21ce21d88e090d7103c1f9484386721bbc16842e38a0e0b7c171874f235a0f1a2e9c507087613b438b87311fd61adc16f82e3078e174c3a748378ace0e2a3f2c50b0fc920c627681450e6118d618687570e6913e62208cf689c7183c2cb42e18c6a0b8225cc3d50bfa21da23ac385024d0b3e3808724823313ac08c42a185420b3c49443698ede0022168c50b05a10d9e7da80a486c7032c1f9435389c60fca167c2cf126e126c24b84911216246449088cb05af10ec60642d18e9a1d44320876e820b041443042cf85a224841508929059e137426d84df1222246449e871706c50b3e1678903054224a416b84f50e220da41b39141021e11d2167c2a112520b5c27a871106d20d9c18f9141059e411216bc2d112420a84494836906ce250c28384f911ba043c27b84b912060d4c16b893d0eae366c8a042d792860b4449085070972240c1a982a1125213e446e84f705ad0d4e150892909b2137c1a9893c89f304ac25c890286cb0cfc82342d185a2240c1b28475825623721b2c831054224a4279810f06ca250c27c914286cb043c168890310620a8449484f306d20d941b385152282215c3878843127a11d43ab86cb05a22fc448142d190620a8449484f305a120c615089290972240c1b48365106211d4422885b0a3120c6150892909be24f449b84d90da61f0c4a144b98542193c49442d78e1e0da41b3810f22810b461b483670a2a0b5c42b82d1059e12e2406c4df12b2214216cc69b1f7d0b5e1b48367208a0b5c16c91408fcb13b41a940df8a16037a3e1c50b06a51e26875852c8ed71dac004429f82d60a7a27cc36906ce1c4427c84b88de71d547fa4461816e034a150c2a110e5050e18685fb02850d8e1b181de82330f3c862843b0232045c23083a720b91186012838508c10d8e08b811906c60d946bb8d5d074e0e1401242a1854221aa29fc6bb1f7d140e238895289c30bfc47b42a188420a8449743dd871603b42b3873085430f741ec82a087bb04b446e42eb8b523f246e142a1901a2444150893d09c20bac4a1842310be23d417f831d06c60d9c466853f1fea0d242ec88ed10220f4441c84a507b913863aa894305d71404273834111b210ec4958c5511ea203c243423f85d60b8c11f42a189c213f420d836306ca24f44a1875508463fd437988cd11da0a847a244e1821e106c1b1836906ce1f9449e89190eaa13843798d730f121f0c09885028fcb043c20d836306d20d941b3890b1232250c27087110fca12e44638831106e460c1ee86570782126449b42a188020a8247cc5fd0add228619e823e901b2284181836306ce244464d85e51019) (ReplayFast.packedGroup 6 0x115436584352139017600183c701ee193c50b805d15c6242454e43c78a2204d4001841d078d102e572849715d90f1e1e3861f081617e46038f708817000c2d283c70cc6121408d846b08160a3c19b907f09723af448b882a89733af466084011ede3d5c2bd90f8890b285c02e8ae31f563912205c61f142e121402e8f710be21464365885910c63e643c7848309723fcc2b686470ce230121e3c511026a000c20e851109e2420c3b483650006190465786eb0dca072c1e3861f081517c650b851910b2216c4318f990f0e1e3c25c856d155640bc58b456d860640a47808c77176112e657d85f1205218145e8440b822a0d5c0af86830cfa102a242cfab1f460d1c4088f9915c217c45f58c2718ee2fb20c5c3291586323c24a87810d96120c1d384011d0e062c1048efa88fb26e43dc900e88cf0b247f1440b83ee0a9c2b640038a22000c21d840b073e16c409a444586fe0f32205c50500720fbe08c88e287ab02b42078364828b13b41ea814508c506ae18984ed0876141437286eb0e8624b425c81aa83f70c4c276843b0a0a04541b284d707aa102c65786e50dd624b40d5c1450e71016618d8e56804f270435589d28007144409a850500b211fc22084d1099e12f4241800303560d5c2098026835714141b2873d20fe3f2a013c8ab0a0a016423f844109061b2c00180270aa61a4c0ab86eb0b0e06ac02e8f571c360edc7b2405d980e126c24a8bf31212311a02cc511026a0e9c00180590322233c2228003074e01640c888cf08860e94013805d081e02b43d086f480bb0d9483f86f480b304541cf8039074a000c1e7805908f6100402e41ab8d262b8c0d58bbd0f022324603878f1f560d2202ec0a307de01720abc5ff014601746b5840502ad06ae57184f5177a1cfa0c8c52d01390176455805d208d055e46a83870281017616f82e903f207ec0ab825680b3028c282848100b211041c3814107fe2352013c003079e141428890830eda1dbc3098fbf09de06ac08b805d004e120c3a38127026901761e783a700ba100404e4117822e43f202ec0a307ee01e4435813480b320ec2409199088217fa013cfbf035614c430980a31fc20e1c0c886c50d1e11f2001c51111c61f542338135073e120c378919d08860a3c1d5846b023622ac19b8127057a017412b87ff004e2e8c2e0854300b2000c75b40599eae3a6c75d8eaf1e89000e00180590909119e3ea88e30a2204d4083d19d0882134426784bd073e120c1d5811b21fe42bc7e586f51732161c1ab80278ffe009c23586a504a2061c4768467072e20ac417909f0f36041c03b80eb1bb5119e74d8edd08ce3852476cebd1d763aa40708de48fab238c1cf851111da1f5424148ed91c60e7c288876d0ede0c4c8ce8483097a134422084430dd61d1c1398d39125a15bc39c855b03221a92471c51108651dfe24d849515f11bde57184f5177a1dfa04ec6f7013a009244fc2ff1195085e38c81c1042d219e18e8e568feb24b43fa854a8d331a6449643f589ee0fd241fcb691646086c5c646a5879a10ca302c85106061a941d18be08bf317e45f38c1f0d5e30522fccc1717d21a945f243c7867e17e4302856f078e1994657483b897a45722deca01145628a42de8a1c84cf099c15845ff8c2217fc0a046f78dee00920b3c167222e0f32403cc09176646a45e047f791c614623f7c4411f951efe1948e7886af14b4221835718191ebe28c87af01ad1e9e8d688d48def14e47e646bf838a07ea34cc4410d3118a65cc8c0c8bd7183c36245db8c121bda29dc505023630342668eb110ae19b225dc6ab088f3a9c711401185d62484032830d088e182437185db057612ec37b9055002112ee2238351097614ec4e644bb9242019434e84bb05d61b8c19986bf0e9a18ec15d90a28bb70b14032453b960e28fc546890321d9111e17589210aa624bc0328351088e0bac7fa835105d627344908553125e28fc3c88a8c888f144448885ea86a304ac03242eb924201943b18aff124201943ab82bb160e13d45818ab71c46231c41e85170a32176c49742bf86a20afc6da425f8fd20dc20dfc62905d50196032842100ca10540df41cf89321aac38641bf96022b9c4e6892100ca2b2412f8447063e2c0c48e873b0e2207fc0968a3f021e0b2440788151f263e3c3c5915322b2254c2cf80af016602c436589030d9a1b5415b87ef1546460c36886210c46073c40387f714b61efc834810b0bd206fa223c4471fea2c1a223c755160d097e5808ae7139a2484032883b04be1e9c546425f8a762c1c56488ed139a248403284e91606111c18981e3123a2a3451f8feb156e02dc2ec825e8a77248403284e9088e14ec583444784aa111a41dc755151a2c1c3d3cce9025a28fa12fd00b0592129440788150f4e3e4c3d5878b011a024408e80fb10cd06fe0df825f100901960328afe8ceb20ec1f04183892e4112032c065082e2b240c1892f0ce9060e56480651242060c69e8b0683072734490818301ee2c1a032c06515fd1dde285833f022a1c5c007889f014610fc093406580ca2484564877714ea2c1c18f872d116624bc40b883d0a32176c581477791b21dda3f7c2ff15451dde4978675160d165e5b08516829b178c0a681d880cb340c5808ac900ca27342cb8a75151a2c0c18d88b3102e20f428c85db8936104c56c459794ea)) (q (ReplayFast.packedGroup 6 0x459c8948482802f137400d400d80061cf4006806304e2005c15d87470576120c66c887f1fea0b9200bc32f046a070418583e508b616442ff82c10576408c2348483002e09cc26582fa80c709c40068063000608d4331832f03820c2c16082bb04f21d1c60640638e7a00347fa800307ca116c13882bb08d20b92006c00d082e018a08cc1852206162c3424063801a104c3d080630a0a003401c811904e2000c39e840b0576154c28280af0682070c702840500de45fc0b38b3115c5070e0e18333080a1d3a031c40b04e21cf400680031cca35641f483f105761414443811700c5070e349872882cf1a4c1fa86970cda0fd442b8b35166e345c597400d800604ac0b3827108161cf41409061001a070c30486e3051607da0e1c281000604ac39e81c3080202bc15d917f019a0c9400180cd038614140958167083a1cf4205917f1e5a417424b849b15c614ec5a143258faa168c2e4832507ea2cd2140c1c3000604ac0b3841d0e7a102c15d8271110e45fc140869d0dc63acc6f9855b0ac90a0615d8281058203342d8849b0ad6216428b84f509ee2d1a140c0cd0faa196c549416782ce0b0400141678e7a070c001917f081604ac13885c511c602bc140839f001a0aec4438167206d17160e185110f62133428887428acb0e942e2418b8dd21bc40c544cf8dea120a1d0c3a10b810a0614085648387070c001873d08160b1489d84cf0cce32fa267c30b05760b14443850502560ccc6a4874d0b8e2ffc898919f0e6640dc26741c380060aec0e183ff05cb120c3f78c0c84e30b1400141c38a0a000c205873d061614441998d4905820ffc2198c0d20ba0f3402e81c282f70b945fc40c58382214c3e7817b04e20312390c83b0e7100fe11a81c1061600fa331c0470f6617b62ec91d8899f277c26787f2854b1c5c2f6418b854a062a2f6c4ed218917263c88a448b472ee43c88b3e899f133c2d1883e899f0a04267883f0bda1e445b385c916dd17b65908b290b93179439043a18742161c241428189ba0a0459042518a0e17b20e1c2510cc6432c0e140a38a52172204ec2811459018e051806301391fce5b68791164d1f565ad879117bd1bd622086f48f7f14142f686ef1f3d1c6e28281188d07137c2f846718a0a303424083a50dd2072a2d8c51910ae3e4c33886830b6115ae5708f990ad51a0e8d486828ad7404c56f403f8ad600fc0fa45ff8e3617fc172427184e205023d0c12b0005198e02083810cc51e7e27a84f714911dfe26882788e8f103c49145658aca1e445b883f48e7b0d7c00147298aca1e4452646978d263f8c00d8a428cc736dc0fb465b8652196c64741eda02207b45c0456596562c7400d8b24899f2dac3c88b2483e707e42b281f288170d6c0014279899e1a5c17d418b9a7205020abc30715a1041e7e9872880f3192c416400382ae144403c8511026a041c00181570316198c3d0418b82ae1e7c3a381578a22340c0c5841702ad062e288813502ae041c00182b7081610746038663142e2b4c40389e9158e1b2c13c818a82af1e9c083877f0aa61a4c2888003026a1cf415b840b15a61efc0ab8413180d055e0018b750f021b2c0ab4107820e1e9e2888d02820f000c03e810683f713b449541078a2204d4001876d0e7a14443b6800303f6041a1eac5072321064618c831b13dd055e84e848308820e9c1d28157032107ee09a8509087611fc38c83d503f61dba3bfc5110006041e09a8433020e0e7c8ce876f0eda466c24184bd0882330437587f48817144420580790a2204d4001840b0efe03a43d0c2b708760c3c20e909d0f1a164c37a888904d630c23bfc40b0efe1e7e2888079826a13ac21d81150a121e9c21d909d1ff6442403c878c8eff102c3a3c51108761d0e8ce843281f303e4107473d86ca031c39e80a316ea064239ec36505861e7c37bc76f080a02b2352c58909051a3e58b849715f51a0e51a889d150519c6549889d1489041e15b81068c830adc54145b19492227454b440b96c219042058413142d15b6277854a8817102c20986408817102c28b851909ee36ea205c6410a2e146427a856d067e102c0018511073e22ac4138683092e2a4c588831b0b620adc300810706a612f42208671162d1a0e001833f104e22ac1cf840b0a222a2c57b831b0c0216c415b8afb020e0d4c25e84410ce31bac3a187f48c831464302c77f15ae125c56f45f1962e126c57045eb93a6125c4e545a58a6607222d1c4970a4515b658c849715f912e626f8ad0890b136c563405d862612f422087350bd63faa001c511026a01744398511026a0174242856d000610ec282909d20ba1b2c28c885708023e3c8238ad3062e398a001c56d090a017401c811503be000c2d2843b0972472406686f709362b3a2b6c48500ba00e408a81df000616942b685a3022a14142f845a38a32218c3c7843b0a0a033484e905d0d9610042d1907f155a2eec72b45f9822a1fca2b6c11500720174282856d0be313b450c456d890a017401c811503be000c2d2843b019a427436583c70dee126c278c909163112e630484ed06261ce435b86b303960e943c6448586ca0174200878c878f2aa424d8a9c80bb000c20b851100ba04d201fc03f20f90176001841d00060f1c07b85a500ba2b4c603851910b2210454d8c07142e2b1c5678a8515862b1435589e906ea) (ReplayFast.packedGroup 6 0x6d450587ed22dd05562e48d7a81571fe43bd81b30155054e6408f8a827b0b9c07ec2ef04d608b206ec2e10ea60b9484d86ed02ad00665748acb00320374584831f0c022c32071c4690c510376565801901c603745848129148203f411b856b157235bc1648aff023f203c08bc2830bd503f618f819706da04f41a440e38032038c07e8615047a04a45208ab91ade2bfc1618aa505fe1414189831f04060d1c4078c550882056207ec12903fe0af418f8a41032e0db453b8ab91166203c40882950fd220e40dc81b681c7006406ecb09025229043608a8e81070c4c0e081f51f820cf438c8d0902ba020c32686490bee130c2a540d989da1ce41be80b9838a368a055c313034502563ba906a810308dc0e0833d0626001c06c80bf01ba3f040f98585125a14cc0c0862c80e710ec2ff4019959604a400c8a4116122c3418e8ccb11a10066565809501fa14145848b0f1572054c8a78a8f161600640398aa51ffa0b0c0b38a5d0b5605ac77f90571dee02ac3a4407396162ae41648811062604a459e868b04ea0bfc12e811f0bb21ccc34d867b028e01cc12382c680e7355c8dd81f48033054c8a783130a0a006432586eb074a1d441748073154a0b0c44381ef0b3101ce28283a503fa033c0b6818d048e09d42928b0b15ea0e4c29886ab1e1e3c7479e8e0106ea41d200ccb091572054c585914f151e0b2440a878b0fc6203c3fe87f1039a24940948a41167a033c00c8aa50172038c31082c314ba16ac0b5819b03320834107802d05b60204039829881c72c2c8a78a8f15722c24282875105d20b0c4438a5d0b5605ac0cc814701ce3e3426a8ef081732a94585914f151e0b2440a878b0fc6203c3fe81cd124a033c36586e501c629742d5816b053e131c0cd8199017200b403940e3925a038c0aa40198a0a006404cc1ab216500665858ab90a0a2bd4355816d048e06f40b286cb048e0c4c28287170032120c41d8481074e045c04c416d84ea0b1a0b2c67b028e091c0de86cb0ea20b9c3da81890d31054e584836d02a629da08fc11f0745054e0948a410cd604f6585811f902a1e2c84b841f15b503f6565812914822c24587831d04a20adc5858621154a0bfc1a488150f160af47de8a5c812b025407e8acb0252290457f8ab903c22a9442f8af511ce2c2a07ecacb012a2c3c57f8b0b0a163fd420383390a521494293874d02da24b436583130e6620c434d8af5091a25aa04acacb012a04a407e407381f604043ba87710f2a1f2c03981530bc2425a07eca4115fe2c2c55c84fb02061b5c14e82cb07d1025604a8b0b0eda2b2c15e812914822c2457f8a5d063a13ec16485ab101e204c7c98787023e04f40b280fd15e9059627683130672142c27d811f083e059409e81790d361d4413784e30e7104f638684710e0d04ee09d813d100905e618986cb0a7a359a07ec6ab056e2a9204ac76d012a04a407e8179159629041b68a7714ba19ac15b881104be2a9207ecacb06da29dc31b8a8e812b04a4067816d03fe2b2c520892515fe29dc15f84fb0602025407e83e882db0adc0948acb14820db453b8a8f154a19ac0da88110fd245bc0a4816c857f2b2c5208aff14ee0c7427d8b4e85470dd4726421989fa0c7436a8f3722aa02bc46188c9045620043c7816904320a6a0bdc4c7101e22c201fc1491c6d00760e0832f04960c2c38b87610d3a182420585910dc6130c01f817b003a45ec15182be80bf0c6c12e805f141518ee7cb84868beb1b2c8174229a0d2225c1b841b79f1e254c8c185791f2645648a980510db603ec14a813b036e08a404985c88133110404c453587f211ea053c1a507b6029a07ec0fd054105fe2aa817e85cb1d4c17082e50a4a17d21bec6b30d6e14d20abc6e70a420df40ab45f58c7617d2117c301217d068e0fa81a30e7105e6060823d02f208ba0f5c7530dc60b8436480ad0b1a07aa37ac60f0e5617f429e826f0a6918560e086148dd322fc5978e8d167d1a5e45f8a348d0b3a3454246638da627a2167c303063e146c5c48f8b10223e3c7cc82cf13f90bee17d83a28cb73f9478045ff89da46d42e94381870216ec1e645ed86020bfc4f044118ac6159c7c2415983823e3c4a986cb230618847c99153015e12bc2088469125a33c40ac81408bd73e3c7c98d8912e1176e05e80bf0049172604a82a08b8b13d452443d58ea60f522d8c301145d168e3c590688b23038c205456b8182001a2b4c3450a2515962f48ec28a47148c0f4453ba10a2c62138c4dd04e114e6515886113d913360498a2e89970e7c257426d84da049a04cc099125a07e40fb81c50a72057c0a044af9f1e14147588953099a43ea114c1d904520f8202ec43b00b9050e277814282ef015c0bb4475822a11d223ec48911bd116e2ac86fa88170c4c2ed42258e3e0892008c00300210fc60678662837b0c640de43ef8a0a28621f4c31d1a4105de2c0817687cb13b42b4434b8626182439c432586021b0a17dc34b1c450b9618881eb0e690a2e26e8a8885030c6c50842798bca322a138c90b10c217bc2578db8830b39cc568415786221ae439941058606041201ac29102ae2e7a006c0470bda0bd2001c00d000604ac01a908513b2061416e847d13ad070e7f98c0c806b06140018505057642cc8cf803507dd061639e800d00060d6c2f58f2c82cf141c821877880c7))) (q (q (ReplayFast.packedGroup 6 0x13dc20c80cd11d509be566826f050f2b3c24b849b158e467c561426f89ee2b4456784df0a2a21743c5841f1586106456285e5212d02e613481eb04de02e2141c4db15ed09be20c826f03f6107c302426f83f6285c27b88ea81732b3413481eb0832079c0fd8485064e13dc5678ac5158e258c24b83f5003621740578ad3106a1e2c20f8ac30b52425c1ba85e9078202e4536426980fa28fc03e81e703d609a451b8a430636106451d8279148d09a603e826903f609ae522864f092e28f2134c07d146d079e0428a8083670c7481c419989be1e140f44085858201f40cc8a31150a02140f58431050d021643c808483332a4c548807d010a40c451884f709be0664248849b092e2a14181820703660adc5448a8d087644f48848bb50d36286a0d9c41f1789066626f887515090216160808482b70cb40cc408580fa06cc518808502b62f742488bd482b72a34248848f09122f1c5e88c99056e2f3c0f38bb8810b01f40d98a31152a2a14042828b02b62a340818640810b0214546853f1516095e5b0847c810b2a3415b8085101e3e4c64e8a8283d701f481841e789ba079a0d9c07d14622a540fd81b304ae2a4a0d9c1fb036613dc5e4851510c61e3c1648a8481730e542d490970cbe176431080b91be643cc375854a836706cc0fd841903d5095e24b8a8a83d7000c0f58bc117a22e74118c4db045d07ae24d849708262f120d9c41900061464431878f03662f043358b9c83671464431878f150a19ac0d941e782060bc20dbc30109b61b0a042c66b14cd01f603e808502562a1203ec12b00fa021454d40e9955629a48468aa680fb04a4095808500fa03a415b862b036e019456784910586095c557826914a503a6074807c83a31d4c42f41b78a2204ac1b280e903a207ec0db878c83a3000c09581d106ca02bc5368acf158e2abc0da84970a32215c3f882c30e8a294a03ec12900f9071624881c480fb0214095807c82f312242488af880fb27145698acf09ea01f456284dd02f2000c1378ac882f31374536918715a20adc55791a90922125c56481fb158d01f6288807d000607ac5678ad315921b4c24881e715a101f6569851114da09ac56884ef00fa08c40bc426b84d6105c5664231959a1764118426f8922469c746426b8bce08c2133c3290042422458841df83be467c01c408582520212128c4910cc506661888198844f124424d826519322b620e8c33f20fe09443778267056a0742101c4ef0c2605e20cbc5690cb9021604281971501066635d885f21ce1db20cbc0850332065a0f5c4ef0c26105c0bc419983322a4a0d9c1fb04be2e6a0ccc341041e07ec12f8a8a832f02140cb81eb033203a41a085110ede02b4310829114ce2a5431f8a9083332a540cc8a96832f2a4c042c085032e2aa40d981eb9e4e00420d9c34114d2282c40b883d03662a840f58f5100c907ae38b81150bf2077c1b28a9f050a2ab20d9c4970a3102160cb8085002213cc18d8aa9092210245554085832e0d045cf88b1102e20f42888aa9036607ac3b780ad0a320cfc18a8511092201944218365010a103c3bf8c0c83d70d045cf88b1102e20f428c849b083a2a720d9caab155a066626f82ce832f06640cb81eb000606cc1a0800300ca13cc16e88ea83670d040d9806483d70d040f58255044e080c15b862b0586270c4dd826982d63bba123c11508f621aa101c31b0405089e1a089d30922125c03281fb139507ae18d80e90682274c0f58203840613d44eb420385ba411418089bc83d707ac248806483d707ec20e8602838b1b4c3c04199838a065c0cc8511000607ac0088f27002207be27981f50b2d07ae2868717068204542778613001e09a40bc4199802230f40f58417142e0adc17c8a1706362c640cc8abc838b065c0e28203044e07bc074824704bf125c327424795ca29cc1f18af683df285c116849703de29fc8d4823d856e29aa116ca1715fa1cb4539422784060d040fd820f9e4e0192101cb4b1162205c41e8aed050a29ec58c83e301d22c420fac4dd15d907160cb807d038a072432741ef9e8e282a0e2c341022a144435d81c510bd0726209860480fb0c4403e89ae838b24643b641a389b62be20cbc19713aa0c6c0d1801109e60c0c16e9045036712444e941a393aa0c0c16e8341063614441a4895f1916203c40888170d363e6441e89d30c160b3c4fb806503461c6419f80e906ca0adc1688595015e1b2c161871b13b6131c4fc41a38b7a14e421d91091429065e0cb801103460c6c81e41a39e4e2c5a0cbc31b0346065c81e8920832f0c6c0d1895f0d36137c1a085110342065c0e2860b03662bf20e2c51103662c620cbc3410a2210ec884878d032e0d9407481b7881e3e9a0d1c31b05220d2440b883d034624847a88b16834714341a0851103462c6c0d9c0e903571dbc87f41a386360a441a48817107a203c7c784f513fa1b2c85986930a2d066e36f88bf108e1d9a0ccc6df1f71065e14888b110221fa458d8a7f0bae2bc20c9c91b10061a420c4ce191ec6064c77c40078e2e08dc0038fad017e089a00cc425003106063a982e10d9202b42c68830803304bc00c4179862212fa0b6c4930e15059e24c902e82cb05942fd860d0b4a15bc35a84f882cb13bc72388930ada1ae432681c88033106400c415d8bf6183429041598e6a3fac2b0840682af) (ReplayFast.packedGroup 6 0x26c05c846b080e021419381dd020608f20e8c12f03a106de2358407036e07740818abd038a2b020e8c2750136021405c82b708d6101c06e81b7894e136c0d188951569037619381dd1a22040c4e1409b8136037445581b7068228bc522830103a20a4452382cf0811074652282b703f628d451f831905f6124436b8a49066207441618a43038f16ac51641b7813622ac1ac812f146d0486523908d148502fe52389b914760e0c138409b856e02fc0e3809b16060df455e409b86b207a40e38219058602fc0db8301063a026c12184f71f1621e47c9849b0922048455b8ad9015e109c14441c7858607a40db80bf013603741ac843b04d6137c0e38abd1436241434d910915d9071e1ac80dd013602fc0db81e9058610ec13584df059e21e424d828d038e44f4571428d89ee02fc18e81b706020d6406e809b03d20b0c21d826b1f163e4c09080af04860a244828ab28513137c16780dd1436322c34d85ef08ca2bc44538b970ced09ae18084f7162e2afc17d8b1b2016190c28380af08fe11a41794219962e2afc1138b0483d302fc0db830106b2026c12180dd09ee0c4435d885f22ae0b0c332831d08ca229c4b48b97051a203c1738f93124d06de06e8359025e026c12180bf14f606dc1e98a7d059e0bd453f41b790be455c15b81d10cca29ac10c8a7e817f0adc16183590136090c06e812f09ee29b411881fb09722b4428b885710b2045c7cc8ad310c2071c562409b856e09ac18e81e9013602fc459880f10223e4c7cc81a5036e137c7088c9d160102fe13581e9017d026e0f482c301ba0d6409785110e2e13b418886bb10be455c04d876c817f29ac1be8a7481370cf42328463114e158c26284d1087a2e5c14685330ea214dc34a86190c72026c42a80bf0df909ae15b81e906b204bc118cacf155e089c56441e98586037427b81fb03d20c74118826b09be3844144896d1622126c56e8905227a2baa144c8630f1e2062135c31d087622cc40988170f0e20f413584d903f203341448463162644f42d5869b0d061c32135c44909ee0afc28a423187a621ec53e41e981ba0d6409781fb097210ec5368ad1061207a445c883d159a04bc25c84f70a2a081c14f8413158907a673b886103d21a6c8848c10844f124419641b7957e07a455d4165891e2b7a06ec8ab01ba28bc0b280dd07e9059627b80dd14e61f04431878f091a0b2453640dd91560374160826b146d03760b2822706020b9406e840707aa06dc1188af8836f0b9420383d5092e2c6426d822709ee390206ec165044e0c0417281b715f20374118cafd05f60b3206ec3d501ba0c8a0dbc165036e089e17282c1158e12141138acf07aa037456488e7155d05960b28231063a0a7457e8af91166203c7c78e23059b0adc55a429d8602136c19284971c8a2c62118c23105822b1a118c4db02ca0b04113cad303d60a74567416589ee0b94166831d04622be44598817107a258c5728165056e089c191caf3065a2ad2166c48d158e103c17282cd03d6125c09789d2859b0d640978acd159e0b3456488e705310b3609788ff09ee136c28a8859107207fc15b8165155e2b1419182cd03ba03ec0aa82f1883e2b0a0aac5e902a90b9645582e5145e0b94207869305e212fc4de8a7f025e29b41678a7a85e329f4172c40f11560bc41728a47137204bc51b84770a362922172c2f1081e1a4c21882e5025e0c2427b84a1159e233456344a186121b0a172c4f7081e0b92218c9d5025e0c9456842f1915636ec27b840f0c0a0b94218868f06121814250820708260bc225fc4f7081e11dc17244a19622233457b448d825e0d6223bc12f05e910de57b908d15f5103e067835888173f9c55e440985ea2922203c26502f22c0a1faca73092e29ea1f4c87115790f6e2488a7a87a7137c53e43c1a33e2b521d7c48f09222b7c1c9c41315d90e0e2668e5d16590df62798c9d02061f141f4884508ee2d2a1acc2c10f4d0cb61918103112a129c0ee430f82060fa204ec09d05b90bd6487832c83f3137c58b41f3892207d428b88630f1e0b2456740fd89b611f421b90d481431c6419e8d09061e08dc05080fd05ea085a07ec30f038208dc050809b067207e40f980fd0049071e32184eb0a0e39ac37286eb06b2224c2b786bd07063fc20adc3111e82056a05ec5a310b9026e0e380bd07a6026c04340fd817e03f20d2cb05193a2afa053c1a5014e0f6c25083ae868f133c23f4339846e07041878c6c865b144444c43158e32142c88342f98eae217a128cb5d04a22d62172c9d505ca272a178caed14e22bbc47d8ae485cb26f447d89d285c31e444ea40b9858202e2165ca49145e28f427a83090cb640d215ac523148509a61348a42817302e403e82b4857f17c48cf8afa856b1094818429f959e126c561429da3520a6615b8aae84f30c6c13c429189be291a13cc5b1208909be26d8a3c84d328bc0f48a4683d72b3c24b8ac68173079c0f5826901722b2419384f704de09e43448349102e20f44b1841915cd09e643c8b0484df07ac13480b9159213dc1378b03044e234c573426f959213dc4758419125d02e60f3826903d602e41378279052213dc5898b110606233414ac49b15ee467c56e4291864e13dc2048b1284f30a4419384190532125c24d8295233e17c413c8ad485332bb413c8b16852b2b9413c8afa8523)) (q (ReplayFast.packedGroup 6 0x32e2f48841107222041ba84b5096e075c22a409b810a28ca033c12b00ce04a404d80fd07e603dc065807d023610043c6816306a103f60948511010a019c04d811b01fa1bdc054850f0e32045428884ed07f61e24219840106fe111402281ad030903f608d81290152026c455825520fe0d941a884f301fa07cc6f040fd85ba03f20c2c37f08ca377402240fd81fa27120b1c4f3019a145c42c8f9902c62d840c24181a04e274a08dc12b00ce04540ef809b0a22046c20b81aa8237026c03388ab0252021408d825507ca046c08a84eb062a10fc1e7847511560d4419f87191f7632bc1f984010826119435b872f033e3f3c0c08fe119b6029c15e912503da40446c784911705060629b82732149046e303818081fb02142f681912075026e09580fd0236026c0948067022a0194284843b08fe42cc2c988ab028a01f406686cb09ea145c5068fb910b20ca47cc8bc323122b3a08dc12b14fe03f408a8067013604a4032843b0a1211fc8598593028a22ac08d8b1b152e461c57841458876051415240fd813604a4033811503be0d4204dc0fd0256026a0b1c0cd09e62bbc3a58aec8137026c04281c902c608045628acf09ba124436989e9042b22ac5424201869a07d439641c9953e2a6c4708aac81fb29fc0428a69039203f204dc417013505b61a681d11579058e0b18ad2823704a44eb409b8256046c042816d042a080456788ab1ea239b404d4201810a080418f84f3060222cc46e880f1f1e42244558a92845b275c4e089c5069a274a10acaa716220d34566420194d207261a68a7a82db3f8c0b1cf27163102b636b816c81371a14567406780ce09a44558067013604a40b18365015e272c539807d16c22be45458a0b0c7a20443108f99015a462457d875315ee0f8c28c81c915c9058e094835116c205e428c406780ce04a4095851101360cfc0428215153622ac0f58acf0d56058c5688c7705a222d436588a482c7021454d8acf0d5607ac4e28a6d06ca02bc26d8719022a03dc12a851923461fdc42c80890126210456284ef079e0c54123843508aa0dcc209840507ee2b0c657820102c50856095809b067e22ac03e8b61045a08541fa8518845b144416886cb059220444098f990f0e31dc58b868f205d085645581290136019c1b280af042a2d8407b825f162214641f183930c09085604289bd137e0c6c505880f0fe2424c3108caf004e274c365849712d5019e12b806701fb04ac536408b8b4229f2033c12b115601f41828257045a136c04d812900ca23fc542848908fa06d442c885d0fd221047cc87ab0f1631dc5688acf0d561d9407e80f101e60dcc1f980af01ee2b3412a81db0b3a03540698ac500ce022404584ef079e1dd41fb8829080243fc85e82151e3909c6355869084af04a41a0825700c908b6094822d02562712116c12904ae273204dc09b010a2a845398afd060a13d40958ac7045a22ac54588dd082e2bda134c12b158d026e455807d013609a4095833720fe2a145698a6d015e06d418281eb09ea0ca426d851513d2215c42c885b0d961fc43fc8787041605a41588acf057a096c355870d2366294a135c1c5159d09a604d812b15a62abc0f584db23522b3a04dc8ab00fa04a41a082ff048609ac19b809b00ca0d2440888130f0e09a425884b309ea29fc54b8c5d057a018c12d8b190562125c2fa409b89b6026a135c8ab00fa09a425884b309ea29fc560805f152d09a6455807d04860bfc26d903a84870c6c18f8a96847b2b4c45f8aae83a3219445f419b946a46a45244157848645aa06ecb19157a040c0cd40bd8bd202f4289409b89e616da042c0dd04ea026c03e8a45047a09d404d807d02ae037414880b9010a27dc431878f141628dc13a809b0172021403e815701ba0a444fb88571f1e3a3442c8f9914924214134415782ae13740e891570bb2037413a809b017201f42888a45147632640ad8a39148616a47a88243868a19820abc0dd04ea026c05c807d02ae12445224157847a09d406e809b017213cc03e80850a2a218c3c7815704d508f613a80dd013601f4517415784ea026c03e80dd03a20adc05c84f30a2a215c7c786e905f2292206ec275013602e411e849101ba055c04282430c5e2b3c14083ae848709d404d80b907b608f611e84df02ae09d404d80b908d60adc10c40dd825e055c13a809b017203740428491162e086c4e940dd84ea026c05c808501ba04bc16e88bb1f26008a06ec12f04ea026c05c8085056e03720abc2750136021405c82b70582055c11e8491048609c450583e9101d09c62488ace848709d404d80b902ae0f6c11e415784ea074416091570bb20adc35d831101360214193810f017211ac2558231048606d4505830102ae203c4028147189d090e535822714f508f613a82c1056e026c0428327017213cc28a81dd10c6040c3c7823d14162aba0e8c275013601f405c84f30486074451e8a45145e23ec523424384ea026c05c84f308d601f404281d113ba090c1378279146d09ae5058a36848709d404d80b900fa07440428a3d148a28bc23e885710ba3e3c3c58e8d1492090c0f48a4284870ccc41341e986661d5c3e18d2b09de188448f8a3a83a309d404d80b903a2136c0d182270599074613a809b017211ac20381d1010a0c9c27981dd0a2a040c431878f03d2282c14c41e984ea) (ReplayFast.packedGroup 6 0x2c5c24b80b281bb019c04280dd061228cc27b88cd155103760428aaa80db014412b8921010a032c03380dd03ae13cc03640dd9556291c15d8192817b17a404983708163095c02880b109ee02f418280850c3e136c06580dd16260b843478b170a2e2a54355885b0f0e23f4531823b1e51037684688cd162102f604280e8816301440338a471b760ad2047c79f024101ae3b082411e590146013841d00d6032c01384db00ce014452184f71622125c8b58d1110ae2a4404791631629023e7c78f0909962c02028c08500ce032c03580bd09b6037c27b87910a2e215c42c885b0fd221043c380dd092e1aac07888fd00a2052c8b182c5149901467c78f93021e0c14388832b1fb2169c8d4915922a63c2409d86cd0da2188c02880b102161eec3ba88f5011e05320a5c0cb058a299206ec06b01be136c3c880cb1526458c26d80df09ee145c42b80cb004e2c6426582bb01b9037e0428067019602f426d8a45092e037c518814b0a3221743c581e88297006c52440dfa2c6136c24b86ab149213d48b5819b10b61e1c47e82b9145902f655384db14662aa424b80bd058a293a05ec4f70a2e21743c5830d017a41a454f85d906be1cda035c25713a2095c06f84f70196009c26d89d3092e01ac19987570f8634ac2778621032e2722035c4f722d6215c7c7806b13ae3c244e640df84ae019c4dc406b90ae132c4eb403d9376440414040278c0a019c013803d15be45f451c84f7119a2b8201ec085004e187c065803d00d613dc036837b162e02ce35580b30eb63dc2059c2bb045d01b60428aab11f62aa2035c0cb00ce291c5229085059500f626d8067010a00f427b80e906f6144c58b8b1310b616a40e7403d856a291a013c257004e019c4e380cb09b62b7c51c828d007a458c571403da3520aec55840278196095c033806b0ec23d0405480df004e06b414e908509b613dc28988591082215c7c78f9310ba043c12b80cb010a055c18281b708d6097c388832b22a6456415980b1016603c48d4810b0f761dd40a580f306ee01b401e429d815206041518aec84bf2c6457886ab0126097a0dbc0a91ca2060404988f71e122bc20d6ce5d054628ea0abcaad155246a415d8a98804f032c842802681bf3d043b084110715009e04280cb13ae274c01384470576270a035c25701960a7406f84db04ae032c0338085053e043c27b851310ae216442e8f9310820b3418281ad08d606dc388832b22a6456415980b10166055c58880f12352042c55d87bb05721dd452f814b01e601ac1bb803d811e00f20abc4db09ee144c42b8f8f2306254c2bc8f9322a602cc388830510b2043c19582b322b211ac42e88351a22032c311815705a22a4a0abc4db0a26216442080f123521b342d4810b02ae1eec2f188f485a30cbc257839504d2298415c823b081506de26d82d0835b136c27b851310ba20d442b8f8f1f260b948ac8953036e2c0c58082eb120616a415c81ac836f254c1958f09036e11cc58882b904d22982172c4db09ee0b46289885b0f0e2c6458a86ab1b4d0b3627b851310ba20d442b8f8f155a2a9c55491a91e122a6455182b9095e293c15fc39504d10a7e51984db148a292452184f50b52144c42d81cf8f0e073a14ec0cb04ae019c0428511053a0a7c1aa84ef08650a7e26d89d90a2a216c3c389c113a627442d481ce853b273414e80df81be238a14ec9b909b6275c2a789d2851b1e445434289955627044788a3304022ab2140c1491dc509e67f18697147d09ce4e08791146509a603785ad0785095e09780ca845f2c6c57d8abf09762c5a0ccca5f0332298a0cbc5e9032d064e5828afb162e064c55f40dd95f2037458141dd8a3221743c588591072024c2f48dbf07c2468c3d7859f212e095a0ecc51910ba1e2c42c88390fd2024c2f48dbf07c2468c3d7814d212e09a203ac4dd09ee145442e878b10b21fa418280930bd2076c1b8822f03b219843d782d5077a01d40ee40d7812617a46df822f01ae034c0a6826980920cd212fc37507bd03c6355843901e2116212bc0b30669064e3558192848f1aac801422f8cea258a100c4f7211a1e442a641f389ea2d220c1c31d09ee060a0f6c367074507ae27984912089077e35588fc83af168423e41c9957e31dc55a40cb80ce1444065813483670d345224185819a2bbc57882cf15d9032e21280ca82cb06140f340fd89220592065c0cb159a032c07e841909ee29b456285e912c621743c58acf212e0bc207ec0cb01f906b62e38f6482ab1ee440740cb835a193c065841909ee02140d98a7114d205544b141b389ee19ac40b883d12c606cc573919f080506ce2488aec835b193c065841900ce28ec5b0896309e6291451f81ab8936467c51c419189ba28ea0c2ca8d069a2a4a0aac2ff0365032e21280ca81fb019c51b40cb81fa2b1c06580fd03d5032e20c815501fa12140338085146e043c27b851510b22a6c5368acd158a2a140da832701960bc20aac0fd02aa2b1c24a82f082ab03f456380fd090a019c20c8a3709ee145442d878703fe021454d8ac502aa4434365902f159d055607e8acd14da121427b851510b223fc0428a9b108220e442b8f93019e2b4c8a9915905e217a41ba888102aa12d4078845682373e4c7c7850322b103f607e8419142e046c0b1c2ff217d046e042822f14d103f632780671b75)))) (q (q (q (ReplayFast.packedGroup 6 0x9c58882cf229e2c52023caa708322bac023808b810a2c4411382b71575011e0138237008e001c58a82c3157635bc58084dd09ee045c8074083811e13dc05080b912c6215c42c8f931f32226c555808301160adc0d2408389ee258c42c8f991136215c26e8027229e009c11b8f8f1f26442c0578b1b1c7635844b886210106069205cc0a1011e13dc01380bf1556137c18180b91196079a05cc1a1017102fe050808f017e022c06040c588320332060c2b710fa086205fc027229e10640c240b3862613b40ac86f506260362050c08f0166028205cd14f155902ce27b88d28143106454f80a1010a2bb411382b7156502860138237008e001c5788ab31ade2b9c161811f0591023e0948a431466023c04284f30832234c51d408f804e023c5238303014228ec10384f50163453c52440a181420684524408f804e070411b8223008e001c0c88a49146a283445b86df0c42030451f822b01070b0c07140478e3208dc19e808f1a12020c2ed85d90c1e04f40238fa8814b06ac6dd409f8636083201ec1a90079027617f8d3081370cdc136408f813e0ce2045c46b017100767a0801c810b09d405c40758642207a036c233018901ae08a8356805300a405240678552062a01ec2ef0d29003e38b800e806f00dc0bf4027807a019c01f8a2f09ee01ac0138a7d010a29a428b88591f32214453d4027807a032c01384ed0f8600fc0338a2f09ee29fc035851710ae1ee453a8a7f067629ea035c4dd14e100fe01e802700ce02145178a6909ee00fc1e98a7d14f620348c48a75117220f428a849b233e29ba01fc03d0196009c0338a2f09d61c5c53d87c30e3629fc19d8a74807b00f420e803e80a32bc42148a96807f014427b806b007e01b4035888f00a101b64858aea80d7032c035808b04ae275401f861b01522bbc2b287a880031e6c000406b807a0eac02880270892021412b803f00d601b4588919f06762c02036c085004e11240658051007a0eac12b803f00d601b48cf807506762a8c57388f70bd20b141148a5a80eb13dc55481f515da2c0c28b80750236215a036c085004e1124028803d0756095c01f806b13a60b742a7919f139901ae27b89d716322ab458a8af112c6216442e87e90f561e2c06b403f882600f601e84df0e3e01b412b805109ee032c03380850a2e21647cc803f00d64214144406b90a224cc100853a807f270442889d2807b01b412b8051019600f44e38ae10ec23d040548ad509ba024c14682411c9100f606582c5010a095c01e8aab13aa2c5c2f88a630a32052442e87e3033900f60368257019602147a0803d007e293c1e38a9f00de024c3d7403f807a009c27680cb061a1d8439a869b1e8202148808051007e126c28c806b10ae216c7c98787113a4464526403f815229840c0803e807b032c3b08085061a27044e9849b007901b606582c500a213dc036808f211a2b72036c0cb004e02140478a9d14aa2b74570830d09da171c56f916900d9023e12b805109ee032c0138067010a026c2e38877011e126c058809d0332297c28a830d09da16a442e878b0cc217641af8fea816305242d7835f1dcd023e5888a610b5a023c0a4911c8137095c01c805109ee032c0138449010a2a9c07489c109da2aa41e381dd0a322a7c42b8f8f0f861c6c5568f091545023e2d68fd480a3032c028908501960b140598085004e023c43b809b0196019c516919f0161026e033809a811f0144065908500ce28e40428067146602cc24d808f0196014412b80670ec23d040548e5f1ca1023e1488a4710a2023c45c40b380ce2912047c067052220f42e2851680a3014412b802700ce291c0478121017e1c64279871b044901460338a43004e13b406587c300ce032c0138257137202145198a450e2e01441d58449149213d405980dd147e037c46088c50fd21eac3c580d70e3628ea06fce23057228d206ec9b9092207642098a3a8167032c0138067010a28cc52284ed00a221dc516806d079602c421d845f0d6e0e82058c149149228fc369849106de3b82028c05100ce291451c8a4709360ad2028c0510117032c3f2802680a3032c0338a43058a019c04780cb004e019c042830d09da171c8b4808b02fa28cc52280511459022e59c8b1f168a01b62d5805182923f5c773402780a2009c5394051804e014403684f7010a29ec534808b22d501b603680cb04ae014401380b3092e01ac05840b3804e29ea058c4db137a3444533406d80a2009c0368a7907ea032c27b84db0a2a216c3c38a7b0d5623f41628a4a80db009c0428a6880a3019c5178027804e032c0338a3d00a201b405890850d26245457e820115f502c68428f41142e2be457e832b1f721b5415d8ab480db019c0138a3d09ee10dc042802701960c34036875715ee02c457c84d9142e0d5431a8feb04ca14c42ec81430c3a1962058c0cb00ce009c51e80510f22458c545406d80ce032c0138a3d00a22bf40368283142e068c209833b15e62b5c302851910ae21747c784af106a388c1ca8ab504d20ae452c406d95fa2bdc3368fd915f2215c42e86d50da620d455a8af30572132c2578a5915ae181415f4051804e095c4e5402780da02c402880270196037418280b318ee22bc06f84f7119a132c29d40df8d5e021430f80cb00ce36ec7b8875b11162922059c05101620374042861f0196) (ReplayFast.packedGroup 6 0x32009c00d025602b2007c00109ba2bc2006c007001e0034518400f801a0084007832909be009c00980108043009c008800d0042003c01e805100da0a443588c3d010228ca036c329038a0004288825102b61ac459d890916810146194826f002500f60068027001e0ca4008819100270714522400f8162003600684f7004219540138011001e079c009832b152a137c01e8516801f003c0138011001a008444e84291f261f2442b88c7121a0144784806d09be3444059842701f902ce0138011113a1f244638f0908522bb2036caef082630ca028c89d1f26215c486800101060142007c0270022003400781e713ea20344f9400f801e0b740368026807b0c1c38884f7021e215c42c8f8f023604ec7cc87410e7e036c39286dd0db2172c3568630801b00f4010800d011e02cc3588026816711ac0238012801b009c01e84f7004200443588c3d016602fc44e80b71f263cdc42b86d3121a00341e882ff155100360068413181502fe00886b1187a02e6000822c816713dc000800f015a0f4417f8aac815b0004569403d807a02cc056808e816702cc01e86931a22009c0bc8010816726fc01e800f004e1a4c036c06d002100f60108511007a3d0409a40a58002136c57e403d942e009c00880a5016600f4028c00100a102ce50b808b085239f468840a5937e009c0088a17001e01b619380a4804300840368a428043023c059806d146200844638245148902ce000806d149102c60008a48814b07144e9406d811e0294036833b152502b60f38a9503ae2a2a052c01300db01b444e87c9118e0294055c02704ce0042052c06d113a3e4c42b808f1ea202860008b1880db26fc00789d105ba006a01ec32b038a2a4a009c001152d003e00089d6801b00f44ff4001800222ac0524001800e000403e80a08003001c01380a100da004c007800d00022b3c04581ef00c901b60068001159e003404580650002068c5b0806c8003001c000800d0116083a007c0030eed0006009800f09da000436380268003003400780a5002602ac566800d0116019410a800d004e0c4c276800101662aba000cf5110ba1e2c2ce885b0f0e1eac42b87fd09221b5c05687270e121a6c0008c570e71000612e83210c4a0a6c09c8209049a1fdc00080d2815700344e2400f800e023c248851916c2023c052801301ee004c0068f51138a009c42e87ab014a02ac235850f022a341c00740ab801a12447a88859138a216c3c3885d0f5621042428ac7159a23fc56286ab048e03c447e83f3015e034c3fb808d0051029600380a1801a40c2045c003004d004e009800d000e009c001806509e6137c2cb8013001a001c013800300ca00fe4068ace807b304c2148b408027009c58b800d000e000c0328f2715a20036003803f115600fc0138003046a0c2c8868651002621fc006803d042d01b627985168027070411a830b06661c6428588e9221a1944064887f11aa01b43298013044218440b9403f800e00fc03e808b03ce1f0c26c82c104e500fe0958007011e00fc279808b0eae421419982c501421f0c285917709b213b43a6862102f21b2c28a885910ba216c420878b0f0e02ac05287910cbe071c52240a595260294545905f0ec902ae4e589d303be26ea052ca930b562932050caeb13a22a442148a42811f0044013403f81161d5c2a9803e811704ac013808b011e079c003800312422034549408f8116009c04780070006248410d8a45101a0b04519408f8116009c00380031242023c16089c0811f001c40689d281172a540038027000624840458a4705c222740668f930826215c4868ae08117001c4ea408584723f42041c41315c502060d98a36808f05945424007884a04bc003401788864672003c047159a04a451b84f7000e020400b8007008e04a451b84f7159a009c1898419159e2b144b1885d10b61e2c3c3808315920a1c20f8ac30b52425c2ec870d0d361aac39c84ed158d020e27b802708322b144b1885910821374567846b092208c40598ac7048e0bc200bc007008e04a451b84f7159a005c040cad10bbe020a00bcad301022a1400b808388322b12040c02715a613dc11b81c104462b1426e89631fb2215c6b08aaf0daa2b3a003c047025228dc27b80271536001c20c8ac512c6215c7c9914f010a327414c4007804e011c54d8129146e13dc569832b000e12e4041823708322b144b188571f1e3584040408395a62a6c1358084800f011c5698129146e13dc56680270a22080c562801712c62a1442b8237000e3e3c040c23d15920b0c08b4047810204a452180470106137420c8aea81070c7427b82ff162207ac0c19045052a2c02040c0470106058c06280470106058c26e84ab063a13dc08782ff004e02040458419142e0a2c0fa8349101e2054059900b0f162acc12e830f100a24bc1028ea30781022e26e84f70832022a040c02709ba12ac26c831d09ee043c17f82370382088c50b808f15e202045598e5704ba0c3c408892f0156141c859860f11f1023e01382370382088c50b84dd09ee0bfc2b58ab3061e0b240aa892e81172a2446e8af08107020c09484190321020e023808305fe04a45188a45063601640f58817147e20f405285188107009c0948083148e068405840838162070411b8223147613d44694047811e020c553808b0106023c0238b1309be)) (q (ReplayFast.packedGroup 6 0x29ec03b8a6b0daa459203bc18300ee29e4036832b14f603346fd82c9015e203c40a8f8f082a20d48c1895321120af45388621011e29d45258a6f0b56064a03bc0f514e629ec03680cd02f21d7c536807714f903d647280cd026629b40be80f514fa05fc2ee8a7081eb03340998a6d14f603d453a8d6f069a29ac15b8a6882ff1054066417d819a04cc5368183137a01b4674842b14f21d7c53e40f58876033427f806d0ec607ec53684e114d101b653d817914da0c74066818b14f206040be8a7f032213a40bf8a6f0b521054538806d106603d40c9c4af0f720e54539849916a905f6066818b14f205e4536831d02fa03340c0818b02f201cc0988a731fea106c12a8a6f09323cb20c8c0cd031629e40bc8a6d030b0c740beca7d0c0205f20c1c131019906060668a75030a13ec0bc8a6d063a060c0c081790f8e29b20c5c4210199061609889bc830729fc432908883033fd4533417f883603320bec41514e105e609980cc829b04cc536408f8d961b4c8a682ea811701441b08241029902060478081230e022a082c11f019a014408280ca82e7001c05f416d8fa61ef44a440a7814e011a0b2c3f909ad058e22882f7202e042a0adc3b910363f7408b4073887613a438b84ff047e174c03984d70ba20b8c2b78541043e163c0fe400180021daa0acc0010afd055e000836c82ab00042f9414d80023102004c0010011052e0008c0282870004664413d8002128a09dc00113f5048e00089f082430004626411f80022c3208dc001186d045e000849c8217000424f410780022ae207ec00117f903c60008c0081d3000457f40e38002290206fc00116a503760008ba081b700045f740d980022ea206bc001175503360008a768197000456540c980022492062c00115e903060008b0a817f00044e740b98002297205ac00116fd02ce0008b908163000451040ad80022f32055c00117a502960008bd881430004584408f800230e2045c00118a1020e0008a22810300045d6407d8002281a03bc31f1f6d01b64098891212e0d2417e919480b30004587405180022a3a023c00115b500fe0008ae8807b3d2c0768f6c8033000400c402780022a92011c00102620062010c001174a30646079187177d006e1f682a680270bfc0f6401180020da2007c96704e1003618384e50bde318416d8106800f000405a4003875601da000c00d1156000400382c1206100060018aa90026000c0088aa90a32215c7c7800300022ab400d8f09001d004600880030036124455440118006193c54d400f825628ca001c011001e000c00d849103f213cc0008b190a2e215c08d80228023000c010800f0002006c24881f909e1003e00880030036124400780a100362af46b7802382562912008c0030036124400780270256028400682350382291473787a31f8e07d2007c011001e008c0b6801a8047000c010cacf0027124400d4011800e023c01380030922003c0068acf02f2004401e400f8006000400d84911631000e0038003007e006c279800d004e07040098021065e08d400784df0a2a215c7c78123117e04ac51a400f804e003411a832f0256003a010c013003613cc000802309be008428a402395a2074455f4013803613cc0008ac11636137c28a885710c63e4c3c78c9d08cd003e00681c1148e048c0114003801e004c02380270006003411a81c1065e0d040958023001a00047c7812304f1011e00780130036000428c802190ae218c7c7878f090e08f2008c31309da0042009c2bb004e0c4c00984ed001a0084008cfbf00da235c35984c90021008600d800f00420d3401ec1f51211008600d800d158a0a1442b8f8f115628dc7848ace801f000400d800f10ae218c0108f931f1e1e3c56082c9193a3fdc11e400f803613cc0008515121a020c007402196c2000415d8ad28027004c349802109ea145442c8f9910ae3e3c01e81c9117e006a01ec02100261a4c028803d05762b1a01ec88b05762b42010c01300022bf458d81d70035004e0108013003605b428c8857001a009c0e0846b00023e3c11e832f046a048c0234013801a004c02c803c8043193c03e801b014a000427980210a2a215c42d8f930f0e32745698001163209c40958b4c80fb004c006800115a60166186802703823efc3098235057a45ea028c2ff03e5004e50b801309ea1454431878f090e006c50b801309ea145442b8f8f117e00fc557800d004e070450b84f50a2a215c197823502463e3c0458001008f04ac13c403f857600f63d3800c8027285c00d84f30a2a218c3c78013059202b2010c0011581004e0008ff7142e006c279851510ae3e4c0008c9d05762b02008c6090696070411c8d1d22f5003600d800d0256004c2358011008d006e003808e8027000454b8011804200f400984f5001a01f400d84df113e00f4006807d019e009c008803f0037033c006807d00a2006c02c880f1f1e105c0558012803701440098417004e01b425c801b183901b6000851111b1014606780270022004c006807d00a201641a68817107a0a145764051819e009c008801306522b1426e826a807b003403e8007004e004413a80b8802700340958007004e0044279800d00fa004c26f889f0159004e01e8001004e004c58d8341000214442a984170ed900f6006807d000e003c013801109e6227c00940218256) (ReplayFast.packedGroup 6 0x124c01440a3891600a204ec3b70051026e1da8028811f0ecc014408b876200a2044c3ad0051014e1df8028808b014c022408780a601143ed8885041215f42e58632810705f408f40819fd62404398407985d601948c2892080e700640b94005800a406c33483e703c9017e343803680bb009c04080ca808f0dd40144043808e3dec0218f88808f011c37f87051ee5011e7be87011ec9010e3818f7080532b7c023808315c213a4099812d02622b0c51c89c700520c440218ae30eaa1f4407a88a110be3fac55886b5150e2b5c47380b715b201e43d68415125a017a021c04702662b0c4328047025a28e427e8133158600a48aa86d5056e2ac2014c0470052108456e4029808e04cc5618a9d05fe04b451c831d0262271c0418ae1120e1954433880f102220547c987f90f56021c558863b04ba07845718ad90eaa1bcc20a807300f22a1c56a8ad707a2118405b86ab0112010c046811d01aa0274189821100ba183c07d8029028e070c2df8186810f0af402381310caa020c5708a550b8e16ac0438ae30eaa1bcc0f182531e65021e0238133158604b451c8131153a219c28088110fd2271c17f808315c213f41a6814d082a2b643658ad5017a1204537851f00b9020e0418ac30266011a041c04708422b74041812d1471020e18e8601082a2b52033c35f00cd01f627680c480cf01f4004807d00ce421402c40678e760aec09580cf00ce030203ec12f017d019e05f800701c6041c02c80270106052c31d825d12a63cdc06588c3016e2004028808b05360cbc4058169060a334c0364063954e019c62986af188500d6083816b00a1007608f807d014200d404380630c12023c3b0824b003a046408380b919720142049c02705fe032a047c03500fa001c1634063800e033c04980b90136023c054806300da22b46d981611151026e03680070126018c06780a90ec20c3488080b9115a009a049c35b000e01b4006803e811f036c00680dc810f028403e811f006a001c7a082c68107041c06086d500b100d601a807d019e0b1409a4063819e018a01ac07d019e028408f812b002e019407b8007006a009c040c059069a030203ec019017d018e012806301b101de04487ac80d714a429540678d4e1aac622400d804e003405c814900ce43dc03b811e80cf032c05c8149060a1fac3f480670ff62044062806b00fa09f2035c0b902920f640e680cf0152024c035400d819602e40a48305001a047c03b87eb0fd21fec408808080cf1fa440887eb0ff6032c05c8149060a019c040c27f00fb0b4c4594067819e0f640e680a90126030406780b902920734353811f09da21dc7188e3304b2019c33c8e3680ef033c06580b902920c141ec81cd0152024c1b881d50bb2055c16a82db1cae20443fc827d12c201ac06284ed018221dc71880671c6501ae22984511c66229c72540678d361c14398867f1c69018e05f8093007d017e0218ad4808b15f48914043804a271a020c4e721890096049806c802f04b400b4021889e056a00bc017004a0084455907f208e0c5c01a802700a20164060810705fe054a01ac12b0195005e09580cb024a02bc0958129004a008400b88ab022a02fc013824300a201640608155090e0bfc407881119021fe4083809b057a018c3d68089008a00d443b843b02be19c201ac14705fe03040628fb70d56047c20b803f012609fc036825b0626057c03382b0804b04a40b94021825205cc1f980170042009420080a6804b00940d7802106a60fcc38c8017022a010401a84788083023c0234035897a1004606402587e61efc09582c6804304a41f987bf0256032c05f80af0e32005c1cf919d097a01ac3d68089058e44dc1e64017825222ac09580170e320fcc3df83530c5604b406180c702e60b1c05f8021073e467420e84bd08860044035902500820e041e5856f036205e412a40218042005c1f9812d115604ac1a986eb0dca04a405f8025070a17e41c480110396017a012c017025a04ac06583530d960b244098787004e031402381670181008600b8509067e0fcc7568126802f04b409480bf0a1204ac4558129002e010c012907f006a0e9482382df008204540aa8007058e01dc8598385028a1b2c3b48e650492008203bc15500ee1da40ac861f1d1e389c0688e5a80ef105c076838b0ace028c3904043817e10740aa40258a1204ac4558129004a100401ad05d0906028c1c5841702aa048c05889d10276020c0df807c804b005c0218129115604ac28482bd056e018c2008c0d20ba120c25e84410de200d4076838b0ace009439c8313049e399c8088077016900d61c386c5004a00d420b876d0e6100963b481591ebe011a00bc0250a5a110c00b8c0d074a026c46790ef01590096284907f208e0b9c17482ed01de041404083a7004a0f5c04380fd0035020682e8081090504161cf919f20420d1a07ed0b30e36028c1c740ad919e42d4040c0a30721017e082803e806b183438e4021800e00d401081430692203c7c7810501b603f406c80ad01021c4439f84b300bd05f644d803e82f30c4c2fe86be829b0c7c8c740f589d2208a066c40107e5023e0478fef1bf1023e26983bb076a3c1203bd05900ee3c541df8f1680ef0ed41db8f2280db01b4517812d019901b6066806d00ee29fc3ae87590eaa29b40c28a7880ef03340a684fd0656))) (q (q (ReplayFast.packedGroup 6 0x8670d8e1f011e3852001c021005e162402684010006228c030800b07fa0fe41ff822b007637546ff8ded1bbe082402380a518d6319c21084e70846135c03c843d08e2380c37c82bd0b8d011e6ea8dff1bda08241158b5f009e37d40518047015610545e5403b805200ec1ff858900c210043be867d069e06342df90db1e1e150c73a8f0d1e163bac75585cb0412021c0bb873b00d63c4201dc02907fe1004030822b1146002c03d8421082e02941bc8e751e1a08247754003805e100402685890042000c1d383f907fe00ec014805f07fe00a41d3850500ae016c200822b089200b41fc846b00f610942108417017e005c08d80a507e201bc06f82a5021602dc090884b1cf617bc084405b880208ac2c4867d069e436c46d8e751e1a016c775405f805a0ffc2008589026e017c3be867d069e06340d385bf21b63c3c1158eeb0a8639d47868f0b0afa082402285cb17a21f6480a88f50d46054202fc40100bd01ee86d8f1280bf017c20a8e671e25017e789840d1cce3994077403b80be00ec6fa855d1cce105c2df405f9bfe37546358c670a0a010402b822b1bda016e10480a480af069c86c90b2807711ac01d8dd6809f37fc0278dd4807700ec6ef404f845637b41048bd08077113c01d80eb200e042a026c02f0ab2162489c402f804200bc04d80891bea0134339868107d6116c701846d004610cc3c18b02809b00bc04d80891bea103401080031bfa07dc04d80891bea10346e781d30aba08746ff857b009a3f3c2df85c71c06162c0c6846d1bda053c02d839c805f00846fb80291e0a1574206802f08b63f3c0fb8549009b108406b402f80523c142ae802100063c7c01786730d02112474a8f210efa06342df852f0102017c78e402f80523c1420681f70a923c8428f80d68043000c09b8021005e06340d3805700f6026c0148f1f009e3bb4782855b0b02103410e8f211c7a3c6c33e834f0a5e020478c85490aa2053c2e5804d0f961b3c3b9407b815a37b46fb8e0303e21c046fa8e051c021574206821d0cfa0d3c6e78dff0a5e01ec6fe808187d6443a03dc58300b604dc2a8814f0b961f2c3eb84c10d9e05d202bc0a70006116c02b8ded1bee37f402d8583011237d42068dcf073a053a02bc587013600a4782901d174500be017809b0efa3c82027cf1d0e023c7a010c02100f600bc014877d1e2500be3be8e0480431624001818d034e00846f6802f1bea00ec2ab84011baa013c2df85590ab637f4700805707fe37fa02bc1370afa01142e587d90fc209348a3404f8cfa3812017d0db081a100410e86731b9e37546ff8dfd029e3e740224021834e06340148021009e00bc775404f831a069c0108029000604dc01785890cfa0d3c78787011e2216fc2ac8f0b0a52100469a81a7015a013c73a818d05860af48408f0d045615f402282090b961f841268bae809f162433e85bf0a520d3c01c8f91058a0af437c847b11b60d72017c67d21b5008601480031e263bdc86d840d080208743398e491d0201c43ca8793202a1f5c0a780451e69000e7678de70006014c04d80291da23b34765858901da2e8a001cde7000600841e48ed080433b3c0278057005e0f1476580211d25015e0018de6809f379c752804b1d9e013c7668e93005603ac02b805300523b44765840d080215747188e7100fe0344040903f031a069c04a81391d8902066f38ecf00ae014c76880291d961034718804f1d9a100473880d11d263a9476c9095010206340d3816d052e3b12040cde71d9e015c0298ed10efa3b6a02bc04f1d9a0f24749804f1d9a3b3c768813d00ad000e0018ecc809f000c6f3402f9d9e029c027802f1bcd013e76780a71da21c0c76c804f1bce3b44767841b00a5015e1e28eca809f3b3c752846f1d9a164c768846b009e1c1476d8ed72162428c8928ed5051e0adc7628571033e015c8088ed302ea151432b87d710de036a027cecf1d4a11bc766804f05563fcc07888ab0206037a027c1b1202202ca017c00307923b32001cecf01363b3c07a80030a3e3b6a001c04f00063b2c01780811dae3b3c06184511d25030e76780d91092414406140819d9e159c040844901b2212482880d50aea0f2c76840818d1a03da017c04f072a3b3c76c846d055e20bc76d879b005e033c8e9802b1d25000e1ca8ecf018e10bc0018ed908da3b6c017c48305d5000e1ca8373079a161c063842d005e013c76788bd19f203f40c685bb04ee000c76b87930f2e1a34828884d0282041407080d501b23b142bd84491daa23bc36285cf0baa13a41888081055a421a082c0f51d9d03f61ca8373079a3b3c8988ed7089a31cc410884d0209031e1ca8373079a00bc0278ecf018e2074410882520a221343cd82af00063b640c6858701fa40b476b844d020b03d406c40fd872a0dcc1e68ecf20a2013c3338ed50af6035407ac46f1d49031e1ca8373079a3b3c6398ed7018e063407680f481ef01cc36240f58ab63b3c2e091311db211b4157882b109a036422480730a61031e7678c731dae00bc02780030f2641441578ed91db6031c061857b08d64302077c419017d03b633e8eda81bb0fcc287811509da1c5c22540db875616d206cc3ab022d03561d5839a818f0eac1cc40c387560e5a014c3bb005102f62d68028816b0ef401440b1877200a2037c06f005102b624c8028814f) (ReplayFast.packedGroup 6 0x5472880d100fe02ec15087a501fe4332001c00f000500a601a8064803b00cc013801c804b195c031401d9d7a007476080531bc900760138de519e633d475e802901363ae475d8e67003a00ec1f7401988e611b475e4011804e0182005c0111ead000e2c48002800b15cc2d99063027d00060008005005e3d7404d8f6c800f1574019838a80030004002c02f1c490006017800100523db2000c033000a00046cf8d650aba084a000c007000a00640008d45002e406c20083ff00c200740c7800a8003351400b901b08020fe4000801b1cce3d8c7298e9f1dca3a247bb8ebf01d604dc024827b006100660178f5280173b947448f751dfa3ddc74f80451f3a0392003c0051a8a383470e8c7b0aba00cc1c5838f0076002c87288a2800b35140028e0d18f6001c7108033002f20dc01f83f908b9001e70c8c7b0b36351400380691bc600cc80d8de9005601840c7801f1bb1001e34380331c321c1463d859b1a8a406c6f48007089200ec87a818f006e3762003d01b1bd23864382802318f6166c6a2801b071a0e2c6e8800b1bb21494228827b006e003c0c680bd031e27445758aa710da0092002c00700a6166c011800500c2062477c840100660ffc742901b1ece3b7c38987d90fbe4054016879910d201c40e680a91c9d00160298d8d1a8a011c0028edf032a005c01d843b02c9005e0238d45000a3b7c00d8e4f080200cc74288371d3a01c43e68f68800f166c003400d802e00647b280b51e9500260068f4b0012386a015c02b0a69010600180130d4900060208000808f13fc000403f8a02000201dc4e7000100d6099800080671054000402f8a3e0002015c51d0001009e20d80008007171c00185be803b228c00590488033014c0148f4e802f00bc70d40138b8e000c7e740119d7611c47b0400f88420002006c00d013600a47a2400d9c2a0224707400981163d5a001c2c50012006400140098846000e2af81af0aba16e42dd80031bf23c1c0458f15001202fc0aa80cd0269002628f8f2c800f001c7a480531e99001e05a80291ec50006011800100ce02fc003800901c6005c02e80e88013019c89340018056000400682bd020d0006004800f0142019c06580bf000e009c05c82c910261e1c40a878b10223e64000806d01060c4c0609069008e176434d86ab00fa1ce2004c0bf001e00240508067019602e416488130f0e20543c5800100da03043b782d9008d003e05f8007004e019c065836300a20c6c00787530022047a007c00d1342041a006c0bf000e009c03380cb001a014400780e903c2013a007c0c1001a014419e8067019602fc00380270592204c3c3800100da3fd488686510d9604340b480851fa2028444c8233006602e406286ab1efd003603380cb0592203c3f88013001e02e40068134802702fc05780b707e6038a007c18d00ce032c05f8007004e0b2440a878b101e3e4c12e8319051e024c000806d0192003c07181e10f8e013408e80e9094a06ec08080fb018219bc00e811f0caa002401980c50d56004c33d80f30ee21f2c82788690aa21982019c50b0131003e03380cb017e001c0138319051e003c32a801d0023030420b803a801f019c06580bf000e009c164801701d220543c587ab1022203c3fe87f104ba0c64000806d014200246a680c10ede1b5c60d800f01fe03143bb803f01ba034c2cf8091086a023403a869f1011003603380cb017e07fc1478007012605ec01a80f8800300340138001056e041a006c011014209d4000810700ce008c05f82bd001a00ca008c0670caa006405f815500ce032c06086550002041c18080bf002200ac1f980af0592203c40888130fe21fa43c3805700a20c6c0da909303b6188401f8017195e13bc1e780e90d9605743f380c508ea01dc1fb405786c600ae0338134800303040338019026a22ac1478001003a19540338019017e05540658073004e0b24407825d06320c040e6805104aa06d402680e30c56015c6f781110226343c1638cdd06320b24407825d18ca1ff43f88811052e0fcc05781bd0c8a3534354869f005601d202bc0670196009c164881104ba0c6414780c90e2a344c0b782c718d2338414b81bd0c8a1aac126802b01d61eda026c10f07a212c4402400180ce032c00080a106020e8c4088f9910c200ce20b803e8003179c03380cb0caa1c7c387831906020324459888d101e204425284ad09ca332c3f887e91f321c8c026800100a218dc0da85c3041600cc402809f0aaa01fc13186250c4e1dcc3ce8011012d000603380cb063222cc4078f8f00b2019c06583191166203c7c9865500023ebc0748c9d009f22ac07140018caa019c000404d80ce032c18085e7063222cc4088f990e4620543c5888d1996195438f80c904c2013402781b900ae1ab435088f51106197402d8001800203ba02dc73b0c65015e06480670196013402885e7063222cc4078f8f111a129402b80598c421d04328805880af009c0648067019601340288169000e02fc0738616809f032403380cb009a01442f3831911660c044078f8f111a12b4252871f0e1e2014149915500b219540338898809b179c18c88b3102a1e2c130830110223e6439187e9111a12b4254880f0e1e18dc1a181b50b8605ac01988050aaa098c0a887cb0ee618942e640478b56244a01dcccb11e500be70f80b11c1d)) (q (ReplayFast.packedGroup 3 0x10042c9803300563a1c80d806107520ffc7718efb1ede00b42bb820900290006001801d0002001c010805301363d62003c007001a00e4019802b002e406c03081870012014c6f58e27003e376a004cf7b1dce007c7504007990a014c6d5400180060034011801d001211c4014804721660154340801b0002001c0198836800f00242388043000d002671480531ef9001e00380531c4e37ac6ed836b02c5001e7bd8ee71caa3a840e981628007000c1ca8009001e008c0058007005200640098f72800f0b5c003400b8006003c011801d08de01040144003801e008c0018041006a0194009800a802b04e4025803500ca) (ReplayFast.packedGroup 2 0x9c017801d000600340008e1b1eca001c0198f731eca02747ab8d9906e6003c01c8017203600fc1ff840100863dc47718f6f1d0e151c3438195000a0044859883b14c200f41ee82c3004900162b9801d1df6191c002871304121f740b8884f0c461b82003ce1b013a3d5c6cc80230072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28796 : (runProg 6 (evenMask 217) (s28796,get4 s28796 0) p28796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h92 h103 h104 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,Z4858,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5699 u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2771,(R (R Z6826 u24 24) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1330 u28 28),(R (R Z5102 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6022 u68 68),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u104 Z2885 104),(R (R Z7117 u24 24) u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z529,(R (R Z4146 u14 14) u78 78),Z529,Z529⟩,⟨(R u29 Z1502 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6368,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3055,Z7625,Z3055,Z3055⟩⟩,⟨⟨Z980,Z4466,Z980,Z980⟩,⟨Z1754,Z5378,Z1754,Z1754⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3327,Z7846,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R Z4895 u124 124),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5754,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2787,(R Z6875 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1385 u28 28),(R (R Z5120 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2266 u12 12),Z6114,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2953,(R (R Z7282 u64 64) u74 74),Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4167 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5199,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z6426,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3179 u64 64),(R (R Z7659 u24 24) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u92 Z1017 92),Z4649,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨Z2640,Z6658,Z2640,Z2640⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R (R Z5068 u14 14) u78 78),Z1236,Z1236⟩,⟨(R u109 Z2121 109),Z5845,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),(R Z6976 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z336 103),Z3882,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5137 u14 14) u78 78),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2316 109),(R (R Z6187 u24 24) u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2994 u124 124),(R (R Z7387 u64 64) u75 75),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4186 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5265 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6470 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R Z7734 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4755 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1839 u40 40),(R Z5539 u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2676 u124 124),Z6692,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z5085 u14 14) u78 78) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5978 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7055 u75 75),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4126 u14 14) u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1486 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z6247 u24 24) u75 75),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3021,(R Z7550 u108 108),Z3021,Z3021⟩⟩,⟨⟨Z930,Z4314,Z930,Z930⟩,⟨(R u80 Z1652 80),Z5320,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3305,(R Z7796 u64 64),Z3305,Z3305⟩⟩,⟨⟨Z1124,Z4800,Z1124,Z1124⟩,⟨(R Z1947 u40 40),Z5591,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2746,(R (R Z6770 u68 68) u75 75),Z2746,Z2746⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z4865 u124 124),Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z5711,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2775,(R (R Z6841 u68 68) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u92 Z1346 92),(R (R Z5106 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R u49 Z2902 49),Z7158,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4150 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7646 u24 24),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z986,Z4510,Z986,Z986⟩,⟨Z1758,Z5385,Z1758,Z1758⟩,⟨(R u113 Z2604 113),(R Z6630 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3334,(R Z7852 u64 64),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,(R Z4902 u124 124),Z1196,Z1196⟩,⟨(R u104 Z2070 104),Z5772,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2796,(R (R Z6883 u64 64) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u78 78),Z3864,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1393 92),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2299 45),(R Z6142 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2961,(R (R Z7331 u64 64) u75 75),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4171 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1568 29),Z5206,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3183,(R (R Z7670 u24 24) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u92 Z1026 92),Z4692,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨Z2645,Z6668,Z2645,Z2645⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,(R (R Z5072 u14 14) u78 78),Z1240,Z1240⟩,⟨Z2136,(R Z5861 u124 124),Z2136,Z2136⟩,⟨Z2828,(R (R Z6981 u24 24) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1468 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R (R Z6206 u74 74) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u124 124),(R Z7500 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z894,Z4194,Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5292,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6478 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3258,(R Z7749 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4759 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1850 104),Z5552,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2680 u124 124),Z6704,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3465⟩⟩,⟨⟨⟨Z151,Z3769,Z151,Z151⟩,⟨(R u93 Z1286 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5983 u24 24) u68 68),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2873,(R (R Z7061 u75 75) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z406,(R (R Z4132 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1490 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R Z6270 u75 75),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,Z7559,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4334,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5333,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6556,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3313 u124 124),(R Z7824 u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z1134,(R Z4810 u124 124),Z1134,Z1134⟩,⟨(R u104 Z1954 104),Z5606,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2750,(R Z6801 u68 68),Z2750,Z2750⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R Z4873 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2029 103),Z5721,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R (R Z6849 u68 68) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z260,Z3828,Z260,Z260⟩,⟨Z1374,(R (R Z5111 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2248,(R Z6056 u24 24),Z2248,Z2248⟩,⟨(R u113 Z2928 113),(R Z7172 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4155 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),(R (R (R Z5187 u14 14) u78 78) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6402 u24 24),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7650 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨Z1762,(R Z5409 u124 124),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R Z6640 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z5059 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u104 Z2075 104),Z5782,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2810 u39 39),(R Z6947 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨(R Z1412 u75 75),(R (R Z5128 u14 14) u78 78),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2304 45),Z6160,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2970,(R (R Z7337 u24 24) u75 75),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4176 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1582 93),Z5225,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z6446 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3205,(R Z7676 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z1038 u68 68),Z4706,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1822,(R Z5518 u124 124),Z1822,Z1822⟩,⟨Z2649,Z6680,Z2649,Z2649⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1249,(R (R Z5076 u14 14) u78 78),Z1249,Z1249⟩,⟨Z2152,Z5868,Z2152,Z2152⟩,⟨(R u103 Z2833 103),(R (R Z7021 u64 64) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,Z3982,Z354,Z354⟩,⟨(R u29 Z1472 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R Z6220 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3004,(R Z7506 u24 24),Z3004,Z3004⟩⟩,⟨⟨Z907,Z4250,Z907,Z907⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5303,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2529 49),(R Z6486 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩,⟨⟨Z1112,(R (R Z4764 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u109 Z1905 109),(R Z5569 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R Z6726 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3493⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z5996 u68 68),Z2199,Z2199⟩,⟨Z2877,(R Z7083 u24 24),Z2877,Z2877⟩⟩,⟨⟨Z469,(R (R Z4137 u14 14) u78 78),Z469,Z469⟩,⟨(R u93 Z1494 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u78 78),(R Z6286 u75 75),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3045,(R Z7572 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z958,Z4366,Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5339,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,(R (R Z7831 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z1140,Z4821,Z1140,Z1140⟩,⟨(R u104 Z1965 104),Z5633,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2756,(R Z6813 u68 68),Z2756,Z2756⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R Z4886 u124 124),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5745,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2783,(R (R Z6864 u68 68) u108 108),Z2783,Z2783⟩⟩,⟨⟨Z276,Z3833,Z276,Z276⟩,⟨(R Z1381 u28 28),(R (R Z5115 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨Z2942,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4163 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6412,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7655 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4584,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1788 u39 39),(R Z5416 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R (R Z6650 u64 64) u108 108),Z2626,Z2626⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1231,(R (R Z5063 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u45 Z2090 45),Z5810,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2817,(R Z6959 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z314,Z3878,Z314,Z314⟩,⟨(R u92 Z1444 92),(R (R Z5133 u14 14) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2312 45),(R Z6182 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,(R (R Z7361 u64 64) u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5237,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z6458 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3209,(R Z7683 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4751 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R Z5529 u124 124),Z1832,Z1832⟩,⟨Z2667,Z6684,Z2667,Z2667⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1253,(R (R Z5081 u14 14) u78 78),Z1253,Z1253⟩,⟨Z2159,(R (R Z5962 u68 68) u74 74),Z2159,Z2159⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7030 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4030,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1476 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R Z6238 u75 75),Z2329,Z2329⟩,⟨Z3011,(R Z7510 u24 24),Z3011,Z3011⟩⟩,⟨⟨Z922,(R Z4303 u124 124),Z922,Z922⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5310 u124 124),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2549 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3298,(R Z7786 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z1118 u24 24),Z4783,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R Z5578 u124 124),Z1924,Z1924⟩,⟨Z2734,(R (R Z6759 u68 68) u74 74),Z2734,Z2734⟩,Z3500⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3810,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1316,(R (R Z5098 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2229,(R Z6008 u68 68),Z2229,Z2229⟩,⟨Z2881,(R Z7112 u24 24),Z2881,Z2881⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4142 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1498 93),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z6354 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3049 u124 124),(R Z7613 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z967,Z4408,Z967,Z967⟩,⟨Z1735,(R Z5370 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6576 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3321,Z7835,Z3321,Z3321⟩⟩,⟨⟨Z1145,Z4842,Z1145,Z1145⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5658,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2764,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2764,Z2764⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,Z4859,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5701,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2772,(R (R Z6827 u24 24) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1335 92),(R (R Z5103 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6024 u68 68),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u104 Z2886 104),(R Z7136 u64 64),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z531,(R (R Z4147 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1504 29),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),(R Z6374 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3060,(R Z7632 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z983,Z4492,Z983,Z983⟩,⟨Z1755,(R Z5379 u124 124),Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,(R Z7847 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,Z4897,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5759,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2789,(R Z6876 u68 68),Z2789,Z2789⟩⟩,⟨⟨Z292,Z3855,Z292,Z292⟩,⟨(R u92 Z1388 92),(R (R Z5121 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2268 u12 12),Z6120,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2956,(R Z7285 u74 74),Z2956,Z2956⟩⟩,⟨⟨Z750,(R (R Z4168 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1565 29),Z5201,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3180 u64 64),(R (R Z7667 u24 24) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u92 Z1020 92),Z4652,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1800,Z5441,Z1800,Z1800⟩,⟨Z2642,Z6662,Z2642,Z2642⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1237,(R (R Z5069 u14 14) u78 78),Z1237,Z1237⟩,⟨(R u109 Z2122 109),(R Z5847 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,(R Z6977 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z341 103),Z3883,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5138 u14 14) u78 78),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2317 109),(R (R Z6188 u24 24) u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2995 u124 124),(R Z7390 u75 75),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4187 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5270,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2522,(R Z6472 u24 24),Z2522,Z2522⟩,⟨Z3242,Z7735,Z3242,Z3242⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4756 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1843 u40 40),Z5540,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2677,Z6694,Z2677,Z2677⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3764,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1267 29),(R (R Z5086 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5980 u68 68),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2867,(R (R Z7056 u24 24) u75 75),Z2867,Z2867⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4128 u14 14) u78 78),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u93 Z1487 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6254 u75 75),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3023,(R (R Z7551 u64 64) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z931,Z4316,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5324 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3306,(R Z7818 u108 108),Z3306,Z3306⟩⟩,⟨⟨Z1125,Z4804,Z1125,Z1125⟩,⟨(R Z1948 u40 40),Z5596,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2747,(R (R Z6774 u68 68) u75 75),Z2747,Z2747⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1169 u24 24),Z4867,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5714 u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2776,(R Z6842 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z250,Z3825,Z250,Z250⟩,⟨(R u92 Z1348 92),(R (R Z5108 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2244,(R Z6034 u74 74),Z2244,Z2244⟩,⟨Z2916,(R Z7162 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4151 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R (R Z5184 u14 14) u78 78) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6398 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7647 u24 24),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z988,Z4512,Z988,Z988⟩,⟨Z1759,(R Z5387 u124 124),Z1759,Z1759⟩,⟨(R u113 Z2605 113),(R Z6632 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z4903,Z1197,Z1197⟩,⟨(R u104 Z2072 104),Z5777,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2802,(R Z6900 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1395 92),(R (R Z5125 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2300 45),Z6146,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2962,(R (R Z7333 u24 24) u75 75),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4172 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1569 29),Z5207,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3195,(R (R Z7671 u24 24) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z1028,(R Z4697 u124 124),Z1028,Z1028⟩,⟨Z1818,(R Z5500 u124 124),Z1818,Z1818⟩,⟨Z2646,(R Z6670 u64 64),Z2646,Z2646⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1242,(R (R Z5073 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2140,(R Z5863 u124 124),Z2140,Z2140⟩,⟨(R u103 Z2830 103),(R Z6994 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3978 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1469 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R Z6210 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R Z7502 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z900,Z4206,Z900,Z900⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5295 u124 124),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6480 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3259,(R (R Z7753 u64 64) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z1091,(R (R Z4761 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u104 Z1856 104),Z5553,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2682 49),(R Z6708 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3488⟩⟩,⟨⟨⟨Z153,Z3773,Z153,Z153⟩,⟨(R u93 Z1287 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z5984 u24 24) u68 68),Z2189,Z2189⟩,⟨(R u104 Z2874 104),(R Z7062 u75 75),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4134 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z6272 u75 75),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,(R Z7568 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z941,Z4336,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6558,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3314,(R Z7825 u108 108),Z3314,Z3314⟩⟩,⟨⟨Z1135,Z4811,Z1135,Z1135⟩,⟨(R u104 Z1962 104),Z5610,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2751,(R (R Z6805 u64 64) u68 68),Z2751,Z2751⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1173 u24 24),Z4874,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5722 u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2780,(R Z6850 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1375,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1375,Z1375⟩,⟨Z2250,Z6062,Z2250,Z2250⟩,⟨(R u113 Z2933 113),(R (R Z7203 u24 24) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4156 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6403 u24 24),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7651 u24 24) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z999,Z4566,Z999,Z999⟩,⟨Z1763,Z5411,Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R Z6642 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,(R (R Z5060 u14 14) u78 78),Z1228,Z1228⟩,⟨(R u104 Z2082 104),(R Z5786 u124 124),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2813 u39 39),(R Z6952 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z305,Z3875,Z305,Z305⟩,⟨(R u92 Z1440 92),(R (R Z5129 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2305 45),Z6164,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2978,(R (R Z7339 u24 24) u75 75),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4177 u14 14) u78 78) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1583 93),Z5229,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R Z6448 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3206,(R (R Z7677 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1042,Z4716,Z1042,Z1042⟩,⟨Z1826,Z5521,Z1826,Z1826⟩,⟨Z2650,Z6681,Z2650,Z2650⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1250,(R (R Z5077 u14 14) u78 78),Z1250,Z1250⟩,⟨Z2156,(R Z5869 u124 124),Z2156,Z2156⟩,⟨Z2835,Z7022,Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3990,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1473 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6222 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R Z7507 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z908,Z4254,Z908,Z908⟩,⟨(R u80 Z1640 80),(R Z5304 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2530 49),(R Z6488 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3292,(R Z7762 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z1114,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3795,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,(R (R Z5095 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2209,(R (R Z6002 u68 68) u108 108),Z2209,Z2209⟩,⟨(R u104 Z2878 104),(R Z7095 u24 24),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z479,(R (R Z4138 u14 14) u78 78),Z479,Z479⟩,⟨(R u93 Z1495 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R (R Z6290 u64 64) u75 75),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3046 u124 124),(R Z7575 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z959,Z4378,Z959,Z959⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6567 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,(R (R Z7832 u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1142,(R Z4823 u124 124),Z1142,Z1142⟩,⟨(R u104 Z1966 104),(R Z5635 u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2757,(R (R Z6817 u64 64) u68 68),Z2757,Z2757⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z4887,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5746,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2784,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z277,Z3835,Z277,Z277⟩,⟨(R Z1382 u28 28),(R (R Z5116 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2259,Z6090,Z2259,Z2259⟩,⟨Z2946,(R (R Z7264 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4164 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6416,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7656 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4588,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1789,Z5424,Z1789,Z1789⟩,⟨Z2628,(R (R Z6651 u64 64) u108 108),Z2628,Z2628⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1232,(R (R Z5064 u14 14) u78 78),Z1232,Z1232⟩,⟨(R u109 Z2110 109),(R Z5840 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2818,(R Z6972 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R Z323 u39 39),Z3879,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5134 u14 14) u78 78),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2313 109),(R Z6184 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,(R (R Z7369 u64 64) u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4182 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5244 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6460 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,(R (R Z7684 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4752 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,Z5531,Z1833,Z1833⟩,⟨Z2670,(R Z6686 u64 64),Z2670,Z2670⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R (R Z5082 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2170,(R (R Z5964 u68 68) u74 74),Z2170,Z2170⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7035 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4122 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1477 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z6242 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,(R (R Z7511 u24 24) u64 64),Z3012,Z3012⟩⟩,⟨⟨Z926,Z4310,Z926,Z926⟩,⟨(R u92 (R u80 Z1649 80) 92),(R Z5311 u124 124),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u113 Z2550 113),Z6536,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3299,Z7789,Z3299,Z3299⟩⟩,⟨⟨(R Z1119 u24 24),Z4792,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z5580,Z1943,Z1943⟩,⟨Z2737,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2737,Z2737⟩,Z3501⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3811,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1327,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1327,Z1327⟩,⟨Z2232,(R Z6012 u68 68),Z2232,Z2232⟩,⟨(R u104 Z2882 104),(R Z7113 u24 24),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z524,(R (R Z4143 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1499 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z6356 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3050 u124 124),(R (R Z7617 u64 64) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z969,Z4418,Z969,Z969⟩,⟨Z1736,Z5375,Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3323,(R Z7841 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z1146,Z4844,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5666,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2768,(R (R Z6823 u24 24) u68 68),Z2768,Z2768⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1164,Z4861,Z1164,Z1164⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5705 u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2773,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1337 92),(R (R Z5104 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z6026 u64 64) u68 68),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2888,(R Z7153 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4148 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1505 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6378,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3066,(R Z7643 u24 24),Z3066,Z3066⟩⟩,⟨⟨Z984,Z4494,Z984,Z984⟩,⟨Z1756,Z5380,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3331,(R Z7848 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z4899,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5770,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2791,(R (R Z6877 u64 64) u68 68),Z2791,Z2791⟩⟩,⟨⟨(R Z294 u78 78),Z3860,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1390 92),(R (R Z5122 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2297 45),(R Z6122 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,(R (R Z7308 u24 24) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4169 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),Z5204,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3181 u64 64),(R (R Z7668 u24 24) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1022,(R Z4664 u124 124),Z1022,Z1022⟩,⟨(R u103 Z1808 103),Z5459,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2643,Z6664,Z2643,Z2643⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3719,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1238,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1238,Z1238⟩,⟨(R u109 Z2128 109),Z5848,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2823 103),(R Z6978 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z342 103),Z3884,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5139 u14 14) u78 78),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2318 109),(R Z6194 u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u124 124),(R Z7489 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4188 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5274 u124 124),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6474 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3243,(R Z7740 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4757 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1845 104),Z5544,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2678 u124 124),Z6696,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3463⟩⟩,⟨⟨⟨Z147,Z3765,Z147,Z147⟩,⟨Z1278,(R (R Z5087 u14 14) u78 78),Z1278,Z1278⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5981 u24 24) u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2868,(R Z7058 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4129 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1488 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z6256 u75 75),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,Z7552,Z3037,Z3037⟩⟩,⟨⟨Z932,Z4318,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5330,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3311 u124 124),(R (R Z7822 u64 64) u108 108),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1132,Z4806,Z1132,Z1132⟩,⟨(R Z1950 u40 40),Z5601,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2748,(R (R (R Z6778 u64 64) u68 68) u75 75),Z2748,Z2748⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),Z4869,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2021 103),Z5718,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2777,(R Z6843 u68 68),Z2777,Z2777⟩⟩,⟨⟨Z251,Z3826,Z251,Z251⟩,⟨(R Z1358 u74 74),(R (R Z5109 u14 14) u78 78),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2245,Z6046,Z2245,Z2245⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4152 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6400 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7648 u24 24),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z989,Z4516,Z989,Z989⟩,⟨Z1760,Z5401,Z1760,Z1760⟩,⟨(R u113 Z2612 113),(R Z6636 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,(R (R Z5057 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u104 Z2073 104),Z5779,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2805,(R (R Z6905 u24 24) u74 74),Z2805,Z2805⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1401,(R (R Z5126 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u45 Z2301 45),Z6152,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,(R (R Z7334 u24 24) u75 75),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4174 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3196,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4698 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨Z2647,(R Z6672 u64 64),Z2647,Z2647⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1245,(R (R Z5074 u14 14) u78 78),Z1245,Z1245⟩,⟨Z2150,(R Z5866 u124 124),Z2150,Z2150⟩,⟨Z2831,(R Z7000 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z347,(R (R Z3979 u14 14) u78 78),Z347,Z347⟩,⟨(R u29 Z1470 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z6212 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,(R Z7503 u24 24),Z3000,Z3000⟩⟩,⟨⟨Z901,Z4240,Z901,Z901⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5297,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6482 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3260,Z7754,Z3260,Z3260⟩⟩,⟨⟨Z1095,(R (R Z4762 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z1868 u68 68) u108 108),Z5554,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2705,(R Z6712 u64 64),Z2705,Z2705⟩,Z3489⟩⟩,⟨⟨⟨Z154,Z3774,Z154,Z154⟩,⟨(R u93 Z1292 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z5990 u68 68),Z2197,Z2197⟩,⟨Z2875,(R Z7064 u75 75),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4135 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1492 93),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R Z6276 u75 75),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3043,(R Z7569 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z953,Z4356,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5337 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6560,Z2574,Z2574⟩,⟨(R Z3315 u124 124),(R (R Z7826 u64 64) u108 108),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1137,Z4812,Z1137,Z1137⟩,⟨(R u104 Z1963 104),(R Z5614 u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2753,(R (R Z6806 u24 24) u68 68),Z2753,Z2753⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,Z4875,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5735 u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2781,(R (R Z6855 u64 64) u68 68),Z2781,Z2781⟩⟩,⟨⟨Z266,Z3830,Z266,Z266⟩,⟨Z1376,(R (R Z5113 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2253,Z6068,Z2253,Z2253⟩,⟨(R u113 Z2934 113),(R (R Z7229 u24 24) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4161 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),(R (R Z5189 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6404 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7653 u24 24) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1005,Z4568,Z1005,Z1005⟩,⟨Z1765,(R Z5412 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z6644 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,(R (R Z5061 u14 14) u78 78),Z1229,Z1229⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨Z2815,Z6953,Z2815,Z2815⟩⟩,⟨⟨Z306,Z3876,Z306,Z306⟩,⟨(R u92 Z1441 92),(R (R Z5131 u14 14) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2306 45),(R (R Z6170 u74 74) u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,(R (R Z7340 u24 24) u75 75),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5232 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6454 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3207,(R Z7678 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R u29 Z1044 29),Z4720,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5522,Z1827,Z1827⟩,⟨Z2651,Z6682,Z2651,Z2651⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1251,(R (R Z5078 u14 14) u78 78),Z1251,Z1251⟩,⟨Z2157,(R Z5954 u68 68),Z2157,Z2157⟩,⟨Z2840,(R Z7026 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4006,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1474 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R Z6226 u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,(R Z7508 u24 24),Z3006,Z3006⟩⟩,⟨⟨Z920,Z4260,Z920,Z920⟩,⟨(R u80 Z1642 80),Z5306,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3293,(R Z7776 u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4766 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5575,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3496⟩⟩,⟨⟨⟨Z164,Z3799,Z164,Z164⟩,⟨Z1307,(R (R Z5096 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2210,(R (R Z6004 u68 68) u108 108),Z2210,Z2210⟩,⟨Z2879,(R Z7108 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4139 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1496 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R (R Z6292 u64 64) u75 75),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3047 u124 124),(R Z7576 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z960,Z4386,Z960,Z960⟩,⟨Z1723,Z5367,Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R Z6568 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩,⟨⟨Z1143,Z4824,Z1143,Z1143⟩,⟨Z1969,(R Z5644 u124 124),Z1969,Z1969⟩,⟨Z2762,(R (R Z6819 u24 24) u68 68),Z2762,Z2762⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z4888,Z1182,Z1182⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5748,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2785,(R Z6869 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z283,Z3847,Z283,Z283⟩,⟨(R Z1383 u28 28),(R (R Z5117 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2264 u12 12),Z6094,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2949,(R (R Z7273 u74 74) u108 108),Z2949,Z2949⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4165 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z5194,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6422 u108 108),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7657 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4608,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1791 u39 39),(R Z5428 u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2633,(R (R Z6652 u64 64) u108 108),Z2633,Z2633⟩,Z3372⟩⟩,⟨⟨⟨Z61,Z3677,Z61,Z61⟩,⟨Z1233,(R (R Z5066 u14 14) u78 78),Z1233,Z1233⟩,⟨(R u109 Z2115 109),Z5842,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2819 103),(R Z6973 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2314 109),(R (R Z6185 u24 24) u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,(R (R (R Z7382 u64 64) u75 75) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4183 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5253,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3233 u64 64),(R Z7685 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4753 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨Z2673,(R Z6688 u64 64),Z2673,Z2673⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z5083 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R (R Z5966 u68 68) u75 75),Z2179,Z2179⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7037 u74 74) u75 75),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4123 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1483 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z6245 u24 24) u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R Z7538 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z927,Z4311,Z927,Z927⟩,⟨(R u92 Z1650 92),Z5312,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2551 113),(R Z6542 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3300,(R Z7790 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z1121 u24 24),Z4793,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1945 u40 40),(R Z5584 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2742,(R (R Z6766 u68 68) u75 75),Z2742,Z2742⟩,Z3503⟩⟩,⟨⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R Z1328 u28 28),(R (R Z5100 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2236 u108 108),(R Z6016 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u104 Z2883 104),(R Z7115 u24 24),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z525,(R (R Z4144 u14 14) u78 78),Z525,Z525⟩,⟨Z1500,(R (R Z5177 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z6362,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,Z7618,Z3051,Z3051⟩⟩,⟨⟨Z970,Z4442,Z970,Z970⟩,⟨Z1749,Z5376,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,(R Z7842 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1147,Z4849,Z1147,Z1147⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5675,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2769,(R (R Z6824 u24 24) u68 68),Z2769,Z2769⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1165,Z4863,Z1165,Z1165⟩,⟨(R u103 Z2015 103),Z5710,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2774,(R Z6839 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨(R u92 Z1344 92),(R (R Z5105 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2241 u75 75),(R (R Z6028 u64 64) u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u49 Z2895 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4149 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z6386,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7645 u24 24) u108 108),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z985,(R Z4504 u124 124),Z985,Z985⟩,⟨Z1757,Z5381,Z1757,Z1757⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3333,(R Z7851 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1195,(R Z4901 u124 124),Z1195,Z1195⟩,⟨(R u104 Z2068 104),(R Z5771 u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2794,(R (R Z6882 u64 64) u68 68),Z2794,Z2794⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1391 92),(R (R Z5123 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2298 45),Z6130,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,(R Z7323 u75 75),Z2959,Z2959⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4170 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1567 29),(R Z5205 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3182 u64 64),(R (R Z7669 u24 24) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4684 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u103 Z1809 103),Z5466,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2644,Z6666,Z2644,Z2644⟩,Z3392⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z1239,(R (R Z5071 u14 14) u78 78),Z1239,Z1239⟩,⟨Z2133,(R Z5851 u124 124),Z2133,Z2133⟩,⟨(R u103 Z2827 103),(R Z6979 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),Z3885,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5141 u14 14) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6200 u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7496,Z2997,Z2997⟩⟩,⟨⟨Z883,Z4192,Z883,Z883⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5276,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6476 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3244,(R Z7748 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4758 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5548 u124 124),Z1847,Z1847⟩,⟨(R Z2679 u124 124),(R Z6700 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3464⟩⟩,⟨⟨⟨Z148,Z3767,Z148,Z148⟩,⟨(R u93 Z1281 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2187 u74 74),(R (R Z5982 u24 24) u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u104 Z2872 104),(R Z7059 u75 75),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R (R Z4130 u14 14) u78 78),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨(R u93 Z1489 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R Z6266 u75 75) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3038,(R Z7556 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z933,Z4332,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5331,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6554,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3312 u124 124),(R Z7823 u108 108),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z1133,Z4809,Z1133,Z1133⟩,⟨(R u104 Z1951 104),(R Z5605 u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2749,(R (R Z6794 u24 24) u68 68),Z2749,Z2749⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1171 u24 24),Z4872,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2022 103),Z5720,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2778,(R (R Z6847 u64 64) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z259,Z3827,Z259,Z259⟩,⟨Z1360,(R (R Z5110 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2247,(R Z6054 u24 24),Z2247,Z2247⟩,⟨(R u113 Z2927 113),(R Z7171 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4154 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R Z6401 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7649 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,Z4534,Z992,Z992⟩,⟨Z1761,Z5408,Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R Z6638 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R (R Z5058 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u104 Z2074 104),(R Z5780 u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2808 u39 39),(R (R Z6920 u24 24) u75 75),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1404,(R (R Z5127 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u45 Z2303 45),Z6158,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,(R (R (R Z7336 u24 24) u75 75) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4175 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1581 93),Z5223,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3197,(R Z7675 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R u92 Z1033 92),(R Z4699 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1821,Z5514,Z1821,Z1821⟩,⟨Z2648,Z6676,Z2648,Z2648⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1248,(R (R Z5075 u14 14) u78 78),Z1248,Z1248⟩,⟨Z2151,(R Z5867 u124 124),Z2151,Z2151⟩,⟨(R u103 Z2832 103),(R Z7017 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,(R (R Z3980 u14 14) u78 78),Z353,Z353⟩,⟨(R u29 Z1471 29),(R (R (R Z5145 u14 14) u78 78) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z6218 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3003,(R (R Z7505 u24 24) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z906,(R Z4244 u124 124),Z906,Z906⟩,⟨(R u92 Z1637 92),(R Z5300 u124 124),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2528 49),(R Z6484 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3261,(R Z7758 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1102,(R (R Z4763 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5556 u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3491⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨(R u93 Z1293 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z5992 u68 68),Z2198,Z2198⟩,⟨(R u104 Z2876 104),(R Z7066 u75 75),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4136 u14 14) u78 78),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1493 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6282 u75 75),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,(R (R Z7571 u24 24) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z954,Z4364,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5338,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6562,Z2575,Z2575⟩,⟨(R Z3316 u124 124),(R (R Z7829 u64 64) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z1138,Z4814,Z1138,Z1138⟩,⟨(R u104 Z1964 104),Z5620,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2754,(R Z6809 u68 68),Z2754,Z2754⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,Z4883,Z1179,Z1179⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5736,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2782,(R (R Z6863 u68 68) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R Z269 u14 14),Z3832,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1380,(R (R Z5114 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2254,(R Z6074 u108 108),Z2254,Z2254⟩,⟨(R u113 Z2939 113),(R (R Z7235 u24 24) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4162 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1553,Z1553⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6410,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4576,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1787 u39 39),(R Z5415 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6648 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1230,(R (R Z5062 u14 14) u78 78),Z1230,Z1230⟩,⟨(R u45 Z2084 45),(R Z5808 u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2816 103),(R Z6958 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5132 u14 14) u78 78),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u45 Z2309 45),(R Z6178 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2989,(R (R (R Z7342 u24 24) u64 64) u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4179 u14 14) u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5234,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6456 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3208,(R Z7680 u24 24),Z3208,Z3208⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4728 u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨Z2652,Z6683,Z2652,Z2652⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1252,(R (R Z5079 u14 14) u78 78),Z1252,Z1252⟩,⟨Z2158,(R Z5958 u68 68),Z2158,Z2158⟩,⟨Z2841,Z7029,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4014,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1475 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,(R Z7509 u24 24),Z3009,Z3009⟩⟩,⟨⟨Z921,Z4274,Z921,Z921⟩,⟨(R u92 Z1643 92),(R Z5307 u124 124),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2532 49),(R (R Z6491 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3294,(R (R Z7781 u64 64) u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4767 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5577,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2731,Z2731⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3806,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1315,(R (R Z5097 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2212,(R Z6006 u68 68),Z2212,Z2212⟩,⟨(R u104 Z2880 104),(R (R Z7111 u24 24) u108 108),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4140 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1497 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6350,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3048 u124 124),(R (R Z7577 u24 24) u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z962,Z4402,Z962,Z962⟩,⟨Z1727,Z5368,Z1727,Z1727⟩,⟨(R u49 Z2579 49),(R Z6574 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,Z7834,Z3320,Z3320⟩⟩,⟨⟨Z1144,Z4839,Z1144,Z1144⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨Z2763,(R (R Z6820 u24 24) u68 68),Z2763,Z2763⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,(R Z4891 u124 124),Z1184,Z1184⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5750 u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2786,(R (R Z6873 u64 64) u68 68),Z2786,Z2786⟩⟩,⟨⟨Z285,Z3848,Z285,Z285⟩,⟨(R Z1384 u28 28),(R (R Z5118 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2265 u12 12),(R Z6102 u74 74),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2950,(R Z7278 u74 74),Z2950,Z2950⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4166 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5198,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6424 u108 108),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3158,(R Z7658 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z1016,Z4616,Z1016,Z1016⟩,⟨(R u103 Z1796 103),Z5432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,Z6656,Z2639,Z2639⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1234,(R (R Z5067 u14 14) u78 78),Z1234,Z1234⟩,⟨(R u109 Z2116 109),(R Z5844 u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,(R (R Z6975 u24 24) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u92 Z1450 92),(R (R Z5136 u14 14) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2315 109),(R (R Z6186 u24 24) u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2993 u124 124),(R Z7383 u75 75),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4184 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5255 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),(R (R Z7686 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1065,(R (R Z4754 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨(R Z2675 u124 124),Z6690,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),(R (R Z5084 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),(R Z5974 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7041 u24 24) u74 74),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4124 u14 14) u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u93 Z1484 93),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z6246 u24 24) u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z7547 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z928,Z4312,Z928,Z928⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5317,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2552 113),(R Z6544 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3304,(R Z7795 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z1122,(R Z4796 u124 124),Z1122,Z1122⟩,⟨(R Z1946 u40 40),(R Z5585 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2743,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2743,Z2743⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3814,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1329 u28 28),(R (R Z5101 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6020 u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2884,(R Z7116 u24 24),Z2884,Z2884⟩⟩,⟨⟨Z528,(R (R Z4145 u14 14) u78 78),Z528,Z528⟩,⟨(R u29 Z1501 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3054,(R Z7622 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z979,Z4450,Z979,Z979⟩,⟨Z1753,Z5377,Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z6584,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3326,Z7844,Z3326,Z3326⟩⟩,⟨⟨Z1148,(R Z4856 u124 124),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5698,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2770,(R (R Z6825 u24 24) u68 68),Z2770,Z2770⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28796 ok28796)
