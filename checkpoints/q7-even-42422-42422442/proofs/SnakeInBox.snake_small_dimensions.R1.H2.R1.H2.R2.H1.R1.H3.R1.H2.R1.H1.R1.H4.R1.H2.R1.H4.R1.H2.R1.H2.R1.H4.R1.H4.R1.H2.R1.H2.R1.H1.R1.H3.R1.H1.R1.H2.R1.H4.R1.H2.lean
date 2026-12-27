import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s12998 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107761669537806) (lf 90119) (lf 90119)) (lf 9002839869819446395028) (lf 1080992019110461640) (lf 116561655595080)) (node (node (lf 11611119757) (lf 130855843250256) (lf 11611119757) (lf 11611119757)) (lf 4362592303) (lf 16577798361) (lf 963880277192015912)) (node (node (lf 118208171532423) (lf 118760409858116) (lf 118208171532423) (lf 118208171532423)) (lf 57730333745221) (lf 3342661) (lf 8855337974269622157364)) (node (lf 8486322024707295297670) (lf 1728715) (lf 116560447692854) (lf 81372987424776))) (node (node (node (lf 4630585349) (lf 130851950936086) (lf 4630585349) (lf 4630585349)) (lf 9076626847213796245654) (lf 1080994217999302828) (lf 112160789561374)) (node (node (lf 14026907785) (lf 7305739405685070168100) (lf 14026907785) (lf 14026907785)) (lf 17114325167) (lf 1720444884563640382) (lf 95669054717996)) (node (node (lf 48932092846089) (lf 127557308317776) (lf 48932092846089) (lf 48932092846089)) (lf 1062963875027697860) (lf 3482023) (lf 123159530881078)) (node (lf 11745452171) (lf 1925349) (lf 1835075) (lf 90169080578056))) (node (node (node (lf 4764852231) (lf 107763145932836) (lf 4764852231) (lf 4764852231)) (lf 12416639157) (lf 1657386792662171752) (lf 954873082769113118)) (node (node (lf 117108525670547) (lf 101166210285606) (lf 117108525670547) (lf 117108525670547)) (lf 1663171) (lf 3178773) (lf 1144026467081895980)) (node (lf 157234323775502) (lf 8929188018558074372242) (lf 1080953530968047640) (lf 1080976074177642568)) (node (lf 25841409253391) (lf 6778560549) (lf 95667712540696) (lf 8560181037701221892104))) (node (node (node (lf 900803497552822404) (lf 129754720993336) (lf 900803497552822404) (lf 900803497552822404)) (lf 1564843) (lf 16443547829) (lf 11677319208)) (node (node (lf 7822230220957885309060) (lf 108863999754296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8486466154191170060422) (lf 3424567) (lf 1008916279371300910)) (node (lf 88255274414891845003001860) (lf 9076798002144061571222) (lf 94568939094056) (lf 14363033686)) (node (lf 3691421747) (lf 7449927719) (lf 10604478494) (lf 130851279847436)))) (node (node (node (node (lf 1204357) (lf 118757188632596) (lf 1204357) (lf 1204357)) (lf 65424767508519) (lf 16040943787) (lf 1671324)) (node (node (lf 112711552966797) (lf 1769560) (lf 112711552966797) (lf 112711552966797)) (lf 4228309023) (lf 16443580601) (lf 1671208)) (node (node (lf 7896026202252887867526) (lf 134153572876356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 48933703852041) (lf 3424599) (lf 15033860148)) (node (lf 31338833174537) (lf 15101321375) (lf 13422362691) (lf 107761266884616))) (node (node (node (lf 4630814725) (lf 7674728322658879438870) (lf 4630814725) (lf 4630814725)) (lf 31339772813353) (lf 140203907735783) (lf 94568603549726)) (node (node (lf 1543675923) (lf 7969876235535350530084) (lf 1543675923) (lf 1543675923)) (lf 1441187619047702584) (lf 140203706269886) (lf 7896017206044386557996)) (node (node (lf 119307280507017) (lf 8781713147352444665944) (lf 119307280507017) (lf 119307280507017)) (lf 1062963875027648652) (lf 3187075) (lf 1008916280579260480)) (node (lf 59926403915789) (lf 1925351) (lf 17046683715) (lf 91268592222216))) (node (node (node (lf 13355786375) (lf 130852890460196) (lf 13355786375) (lf 13355786375)) (lf 12416622745) (lf 16175194349) (lf 14228373534)) (node (node (lf 117108525703317) (lf 8707800042780114944038) (lf 117108525703317) (lf 117108525703317)) (lf 1459221259480481796) (lf 3178789) (lf 131952938975276)) (node (lf 122058542669974) (lf 1098997070630109380) (lf 1278019) (lf 139651399532616)) (node (lf 11745419407) (lf 15638241445) (lf 7379517368183718068248) (lf 8560226073697495678984))) (node (node (node (lf 11476787339) (lf 114362363281476) (lf 11476787339) (lf 11476787339)) (lf 4362575925) (lf 69826975031351) (lf 123157382332456)) (node (node (lf 30238650343447) (lf 130854232637496) (lf 30238650343447) (lf 30238650343447)) (lf 48933166964805) (lf 3277113) (lf 15033810990)) (node (lf 1026919682631049378) (lf 14564384981) (lf 109962102112296) (lf 131955757547606)) (node (lf 12282388627) (lf 15638257863) (lf 15033663528) (lf 107761535320076)))) (node (node (node (node (lf 1204359) (lf 7674728321559367811092) (lf 1204359) (lf 1204359)) (lf 101717107957927) (lf 7315742765) (lf 1835164)) (node (node (lf 10671480967) (lf 130857722298476) (lf 10671480967) (lf 10671480967)) (lf 8523341855) (lf 135256306548920) (lf 16107044904)) (node (node (lf 13745439023113) (lf 8560262136579375169606) (lf 13745439023113) (lf 13745439023113)) (lf 128106595147913) (lf 3514795) (lf 8855301946572114755638)) (node (lf 57728185999397) (lf 123710025179345) (lf 14228750499) (lf 127552476479496))) (node (node (node (lf 10000375941) (lf 8560181045397803286550) (lf 10000375941) (lf 10000375941)) (lf 31339772715033) (lf 1144046262788374702) (lf 954858789117739038)) (node (node (lf 945853788350218387) (lf 108862657576996) (lf 945853788350218387) (lf 945853788350218387)) (lf 175926223011896) (lf 3326211) (lf 8855301941074556616748)) (node (node (lf 972878684850667656) (lf 130857453863016) (lf 972878684850667656) (lf 972878684850667656)) (lf 14027432137) (lf 3359103) (lf 15033958464)) (node (lf 11068532865973856010252) (lf 1990891) (lf 1144046257687216240) (lf 7305793433487435923464))) (node (node (node (lf 11208417415) (lf 114360350015526) (lf 11208417415) (lf 11208417415)) (lf 499755) (lf 1085498367919587536) (lf 1008923974879068190)) (node (node (lf 99516339626117) (lf 8707908129171172032550) (lf 99516339626117) (lf 99516339626117)) (lf 8412634141899923931268) (lf 3162407) (lf 9371909854331165917228)) (node (lf 352291) (lf 1761367) (lf 810734798842003486) (lf 1736908)) (node (lf 8781505959233624260750) (lf 16443547845) (lf 109961363914776) (lf 118756383326216))) (node (node (node (lf 1206988890263601156) (lf 130855037943876) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 499765) (lf 16577650871) (lf 123157516566568)) (node (node (lf 87421443301523) (lf 8560181070686570725444) (lf 87421443301523) (lf 87421443301523)) (lf 57729796874311) (lf 3375425) (lf 1144037462332391470)) (node (lf 30239724216359) (lf 15101272277) (lf 11544059948) (lf 123159665344598)) (node (lf 64324987412517) (lf 16040911015) (lf 123156846313516) (lf 114358739402766)))) (node (node (node (node (lf 1335435) (lf 8560226080294565445652) (lf 1335435) (lf 1335435)) (lf 135801968418967) (lf 132507057823949) (lf 123159664885846)) (node (node (lf 1171597) (lf 6789149506826970382372) (lf 1171597) (lf 1171597)) (lf 12819292335) (lf 2089087) (lf 123159664312360)) (node (node (lf 48932092846103) (lf 129755660517446) (lf 48932092846103) (lf 48932092846103)) (lf 15772262603) (lf 3342691) (lf 1008916279908171830)) (node (lf 3154485291) (lf 15101313232) (lf 1736867) (lf 6125057697579801018376))) (node (node (node (lf 13221666949) (lf 129752439291926) (lf 13221666949) (lf 13221666949)) (lf 35737953443865) (lf 62129856946281) (lf 918834390145351710)) (node (node (lf 86321931657363) (lf 8781713118765142343716) (lf 86321931657363) (lf 86321931657363)) (lf 565315) (lf 3211529) (lf 1008916279237083180)) (node (lf 12617752724) (lf 16175079633) (lf 3539327) (lf 8855401031261475225664)) (node (lf 15906218149) (lf 1876069) (lf 123155503185944) (lf 8707745983091911983112))) (node (node (node (lf 9740205152082650513412) (lf 107764488110136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1564861) (lf 1108019665060905138) (lf 1144037461258649630)) (node (node (lf 6641530511650192507012) (lf 134151559610406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12027736550504384708614) (lf 3359023) (lf 1008906383766503470)) (node (lf 1400995) (lf 135804250415315) (lf 10940039198) (lf 117661972922454)) (node (lf 1581229) (lf 7047274567) (lf 15033630744) (lf 129751499767816))) (node (node (node (lf 112711552835723) (lf 127556637229126) (lf 112711552835723) (lf 112711552835723)) (lf 12685058221) (lf 140204310323383) (lf 1080969471201902632)) (node (node (lf 100615582834823) (lf 8560226106682844512324) (lf 100615582834823) (lf 100615582834823)) (lf 57729259986953) (lf 3547567) (lf 8855301945472603127860)) (node (lf 100617059360903) (lf 15101272265) (lf 12080930868) (lf 6051171642093026263048)) (node (lf 99517816152213) (lf 62129453998121) (lf 123157517402166) (lf 8707601871202370748430))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8707836058382994440206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9002857885867424645268) (lf 7449976939) (lf 963880281889751112)) (node (node (lf 13758603405) (lf 1704016) (lf 13758603405) (lf 13758603405)) (lf 4362592287) (lf 16577798329) (lf 123158724673576)) (node (node (lf 6715326495144419672198) (lf 127556503011396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 48933166948361) (lf 3162439) (lf 13691682868)) (node (lf 31338833174565) (lf 14899888330) (lf 1080963977066709046) (lf 90169080578056))) (node (node (node (lf 1409392645) (lf 1228822) (lf 1409392645) (lf 1409392645)) (lf 9076653869361651826838) (lf 1957999) (lf 10603528222)) (node (node (lf 1712269) (lf 8560118002699601379364) (lf 1712269) (lf 1712269)) (lf 17114325151) (lf 140204243271902) (lf 954858790057263148)) (node (node (lf 10330573028832560988168) (lf 129756331606096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 936861435992506508) (lf 3252619) (lf 1080980471016194102)) (node (lf 8633859947400709554314) (lf 1990885) (lf 1835203) (lf 6789149491433807593480))) (node (node (node (lf 2617434119) (lf 114360215797796) (lf 2617434119) (lf 2617434119)) (lf 12953526455) (lf 1657386792662171728) (lf 7896107270340352737310)) (node (node (lf 117110136283283) (lf 107763280150566) (lf 117110136283283) (lf 117110136283283)) (lf 1728707) (lf 3424537) (lf 14228488236)) (node (lf 105014031999119) (lf 119311307530389) (lf 86871888125982) (lf 1144026468960944200)) (node (lf 61026049777679) (lf 15906709733) (lf 1008901984243531800) (lf 8707754990291166740488))) (node (node (node (lf 1006739467) (lf 130854232637496) (lf 1006739467) (lf 1006739467)) (lf 1466539) (lf 16443416757) (lf 116559909863464)) (node (node (lf 1237015) (lf 114361557975096) (lf 1237015) (lf 1237015)) (lf 1035945575395639430) (lf 3506487) (lf 13691633710)) (node (lf 88255274414894044026257412) (lf 1777753) (lf 98966985670696) (lf 1835220)) (node (lf 7717953587) (lf 6912794663) (lf 123155906789406) (lf 90169349013516)))) (node (node (node (node (lf 1335429) (lf 127553281785876) (lf 1335429) (lf 1335429)) (lf 93694038668630720082395158) (lf 1071986469458493610) (lf 131955086819440)) (node (node (lf 1171471) (lf 129757942218856) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 15638143161) (lf 14228750376)) (node (node (lf 7896026205551489900678) (lf 7969930297422576746566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 57729796874249) (lf 3490135) (lf 1080980470881976372)) (node (lf 57728185999399) (lf 17114587351) (lf 13423370312) (lf 108860778528776))) (node (node (node (lf 10000343173) (lf 8560172038198548529174) (lf 10000343173) (lf 10000343173)) (lf 31339772813337) (lf 1144046262788374758) (lf 7895981169550786134046)) (node (node (lf 10134659219) (lf 107763145932836) (lf 10134659219) (lf 10134659219)) (lf 1441187619047702584) (lf 1148553160883421374) (lf 7379517379178834346028)) (node (node (lf 101715094446217) (lf 129756868477016) (lf 101715094446217) (lf 101715094446217)) (lf 1712209) (lf 3219847) (lf 8855337980866691924032)) (node (lf 11068316684945203691532) (lf 1990887) (lf 117661972586582) (lf 8560117987306438590472))) (node (node (node (lf 10134610055) (lf 1343524) (lf 10134610055) (lf 10134610055)) (lf 12953526425) (lf 132507192074449) (lf 15033679902)) (node (node (lf 99516071190661) (lf 114360350015526) (lf 99516071190661) (lf 99516071190661)) (lf 117111747322053) (lf 3195173) (lf 123159530799148)) (node (lf 122058542669966) (lf 972894631594852500) (lf 14228357187) (lf 1080980472224153672)) (node (lf 16040452263) (lf 16443613413) (lf 1008906382290108440) (lf 114358336749576))) (node (node (node (lf 909820592747806859) (lf 118760409858116) (lf 909820592747806859) (lf 909820592747806859)) (lf 4362575917) (lf 13798700558169410289718) (lf 1080962874132037672)) (node (node (lf 47830836387863) (lf 134152767569976) (lf 47830836387863) (lf 47830836387863)) (lf 57729259987013) (lf 3359035) (lf 123159530815534)) (node (lf 1026915284114751620) (lf 15101272279) (lf 1335336) (lf 139652339056726)) (node (lf 8929043885775664726162) (lf 15638257831) (lf 131951865233448) (lf 7969930265536739541004)))) (node (node (node (node (lf 1335431) (lf 8560172037099036901396) (lf 1335431) (lf 1335431)) (lf 105015777091751) (lf 7584194605) (lf 16107405424)) (node (node (lf 11745222791) (lf 1933420) (lf 11745222791) (lf 11745222791)) (lf 12953575607) (lf 134155989614776) (lf 17046683688)) (node (node (lf 31337759301653) (lf 8707836089169320017990) (lf 31337759301653) (lf 31337759301653)) (lf 119310502109321) (lf 3162467) (lf 109963377180726)) (node (lf 57727112224777) (lf 123709958062288) (lf 117661435084867) (lf 129751499767816))) (node (node (node (lf 11074117765) (lf 8560226081394077073430) (lf 11074117765) (lf 11074117765)) (lf 35737953542185) (lf 1144046262788341934) (lf 1008901984646184990)) (node (node (lf 1220629) (lf 8560262117887677497380) (lf 1220629) (lf 1220629)) (lf 12953575609) (lf 3449251) (lf 918844286689673260)) (node (node (lf 972878684850651272) (lf 130857722298476) (lf 972878684850651272) (lf 972878684850651272)) (lf 15101206733) (lf 3383707) (lf 131954281152576)) (node (lf 11611234469) (lf 1925283) (lf 900805697582202904) (lf 7674728314962298044424))) (node (node (node (lf 13355901063) (lf 127554489745446) (lf 13355901063) (lf 13355901063)) (lf 516139) (lf 7986913395) (lf 8855401012569777553438)) (node (node (lf 117108525670533) (lf 8781713119864653971494) (lf 117108525670533) (lf 117108525670533)) (lf 8412670170696942895236) (lf 3457321) (lf 1080987067414872108)) (node (lf 417827) (lf 48934106488855) (lf 819741998096760862) (lf 1835212)) (node (lf 1433773) (lf 16443547813) (lf 954873082366459928) (lf 8707908112678497615880))) (node (node (node (lf 10537246859) (lf 1605700) (lf 10537246859) (lf 10537246859)) (lf 499757) (lf 140204310421719) (lf 1080963973643681832)) (node (node (lf 100615582834835) (lf 8707755023276515573828) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453641) (lf 3408193) (lf 7379517383576880857140)) (node (lf 56628003282983) (lf 123709622493337) (lf 13087637548) (lf 131956429455472)) (node (lf 64325255864357) (lf 16577781959) (lf 123156980531246) (lf 129751902421006)))) (node (node (node (node (lf 1335443) (lf 130851816718356) (lf 1335443) (lf 1335443)) (lf 135801968320663) (lf 130307497500845) (lf 131956428996720)) (node (node (lf 1171593) (lf 8560036937906308562980) (lf 1171593) (lf 1171593)) (lf 12819292319) (lf 1720444884563640382) (lf 1080981565829988392)) (node (node (lf 31337759285257) (lf 134153707094086) (lf 31337759285257) (lf 31337759285257)) (lf 13758980235) (lf 3285391) (lf 9371846809433940754486)) (node (lf 3020251147) (lf 15101264080) (lf 1736771) (lf 6789140484234552836104))) (node (node (node (lf 13221798021) (lf 130851950936086) (lf 13221798021) (lf 13221798021)) (lf 11511025036863824265240) (lf 62129856946257) (lf 1008906382692761630)) (node (node (lf 99516071190675) (lf 129753378816036) (lf 99516071190675) (lf 99516071190675)) (lf 581699) (lf 3326217) (lf 13691617324)) (node (lf 12617752716) (lf 14430150867) (lf 711652308504789016) (lf 1080987068757049408)) (node (lf 130303739076749) (lf 7047258181) (lf 1080947480969150488) (lf 107761266884616))) (node (node (node (lf 10268778631) (lf 108863999754296) (lf 10268778631) (lf 10268778631)) (lf 1548467) (lf 2007157) (lf 112161729118248)) (node (node (lf 7822122132367603810436) (lf 9002893914660080746552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1035945575462789314) (lf 3457327) (lf 105564793733166)) (node (lf 1466531) (lf 122610110881991) (lf 10603749406) (lf 131955624083568)) (node (lf 1974445) (lf 7047274535) (lf 1008923974476415000) (lf 130851011411976))) (node (node (node (lf 10537246853) (lf 129755660517446) (lf 10537246853) (lf 10537246853)) (lf 12685058205) (lf 140204310192311) (lf 112163608395816)) (node (node (lf 100615985488019) (lf 114362363281476) (lf 100615985488019) (lf 100615985488019)) (lf 48933703852101) (lf 3178821) (lf 109963242962996)) (node (lf 1035927981531652258) (lf 15101272217) (lf 12080144436) (lf 6789041405042750504968)) (node (lf 6936804533563976614036) (lf 16175145191) (lf 12886179904) (lf 90169483231246))))) (node (node (node (node (node (lf 1106053) (lf 129751902421006) (lf 1106053) (lf 1106053)) (lf 1499191) (lf 16040960235) (lf 123158725361736)) (node (node (lf 13758734477) (lf 127557845188696) (lf 13758734477) (lf 13758734477)) (lf 8523358271) (lf 16577667257) (lf 1080973869248479272)) (node (node (lf 7895918115861830975622) (lf 129755526299716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 57729259970569) (lf 3178833) (lf 1080976072835465268)) (node (lf 22542605918217) (lf 15101321431) (lf 12886237248) (lf 91268592222216))) (node (node (node (lf 2483134469) (lf 90170020102166) (lf 2483134469) (lf 2483134469)) (lf 1515577) (lf 69826572574823) (lf 123155905839134)) (node (node (lf 1712265) (lf 101166076067876) (lf 1712265) (lf 1712265)) (lf 1581121) (lf 140204243271870) (lf 1008901985585709100)) (node (node (lf 84122774184073) (lf 130855843250256) (lf 84122774184073) (lf 84122774184073)) (lf 1062963875027697804) (lf 3277175) (lf 1008923976489680950)) (node (lf 1417261) (lf 1876163) (lf 16107462768) (lf 8560036922513145774088))) (node (node (node (lf 10134560903) (lf 127554355527716) (lf 10134560903) (lf 10134560903)) (lf 12416639129) (lf 1657386792662138960) (lf 1080976071359070238)) (node (node (lf 86321931657349) (lf 108862791794726) (lf 86321931657349) (lf 86321931657349)) (lf 11953940559313576148996) (lf 3359007) (lf 117659287601196)) (node (lf 104464276177038) (lf 119311307415701) (lf 13691486275) (lf 15034024008)) (node (lf 11142328850567594852390) (lf 16443580645) (lf 1008905282778464280) (lf 108860778528776))) (node (node (node (lf 9597722763) (lf 1507384) (lf 9597722763) (lf 9597722763)) (lf 104466222563498) (lf 1103514964915290292) (lf 900818886352863272)) (node (node (lf 17044108140563) (lf 118759604551736) (lf 17044108140563) (lf 17044108140563)) (lf 1646665) (lf 3522871) (lf 14228504622)) (node (lf 125906229502117) (lf 48934106505241) (lf 100066497314856) (lf 17047388286)) (node (lf 12282405043) (lf 16040927463) (lf 98966515908648) (lf 91268860657676)))) (node (node (node (node (lf 1597573) (lf 129752305074196) (lf 1597573) (lf 1597573)) (lf 93696104730989123407855638) (lf 1941613) (lf 1736860)) (node (node (lf 10671480971) (lf 130857453863016) (lf 10671480971) (lf 10671480971)) (lf 4228243487) (lf 135256306680024) (lf 1736744)) (node (node (lf 7896026205551422750854) (lf 8560226107782356140102) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 57730333745161) (lf 3539287) (lf 1080987067951743028)) (node (lf 57727112241161) (lf 14967038111) (lf 1671331) (lf 114358336749576))) (node (node (node (lf 11074084997) (lf 107762206408726) (lf 11074084997) (lf 11074084997)) (lf 35737953558569) (lf 9372026984762366017710) (lf 1008900885134540830)) (node (node (lf 14161191059) (lf 7969885242734605287460) (lf 14161191059) (lf 14161191059)) (lf 175926223028284) (lf 3162371) (lf 1008906383632285740)) (node (node (lf 119309428007049) (lf 134154915053656) (lf 119309428007049) (lf 119309428007049)) (lf 22549495889) (lf 3391869) (lf 14228652096)) (node (lf 11068532865973856059428) (lf 1892547) (lf 139652205142142) (lf 9002839845076273135624))) (node (node (node (lf 11208351879) (lf 101166210285606) (lf 11208351879) (lf 11208351879)) (lf 864792845495992472) (lf 16175194345) (lf 131951999451166)) (node (node (lf 117108257235077) (lf 8707836071577133973542) (lf 117108257235077) (lf 117108257235077)) (lf 8412670172896167502018) (lf 3260709) (lf 1008923975818592300)) (node (lf 303139) (lf 1098997070630109332) (lf 15033663523) (lf 1144030867007455304)) (node (lf 131403384971407) (lf 15906676933) (lf 8855256894083166552088) (lf 8560262102494514708488))) (node (node (node (lf 1155085) (lf 127556503011396) (lf 1155085) (lf 1155085)) (lf 532541) (lf 17114783959) (lf 900819985864507432)) (node (node (lf 47832447000599) (lf 7674737355146901635140) (lf 47832447000599) (lf 47832447000599)) (lf 40136939708425) (lf 3391803) (lf 1080980470479323182)) (node (lf 1026919682161262724) (lf 123709622509721) (lf 819749701120606252) (lf 16107962480)) (node (lf 1482805) (lf 16577847527) (lf 112161730035756) (lf 118756651761676)))) (node (node (node (node (lf 1597575) (lf 7674737328758622568468) (lf 1597575) (lf 1597575)) (lf 135802102669479) (lf 7315693613) (lf 15034122396)) (node (node (lf 11745353871) (lf 1949806) (lf 11745353871) (lf 11745353871)) (lf 12953575583) (lf 958573) (lf 15034122280)) (node (node (lf 31337759301641) (lf 118760544075846) (lf 31337759301641) (lf 31337759301641)) (lf 8560226109437932765320) (lf 3228003) (lf 954873084379725878)) (node (lf 57728185999369) (lf 123709958062288) (lf 131955086876784) (lf 130851011411976))) (node (node (node (lf 13221601413) (lf 118757322850326) (lf 13221601413) (lf 13221601413)) (lf 35737953542169) (lf 1144045712696983726) (lf 9371729702649489375262)) (node (node (lf 29138736029701) (lf 118758262374436) (lf 29138736029701) (lf 29138736029701)) (lf 12953559225) (lf 3482023) (lf 109962706092076)) (node (node (lf 103364630315148) (lf 134156257230956) (lf 103364630315148) (lf 103364630315148)) (lf 16174948557) (lf 3441023) (lf 139650862661696)) (node (lf 12684992677) (lf 1990819) (lf 10470227992) (lf 7969876220142187741192))) (node (node (node (lf 13356032135) (lf 129753513033766) (lf 13356032135) (lf 13356032135)) (lf 417835) (lf 16577880275) (lf 9371909846634584522782)) (node (node (lf 117110136348821) (lf 129753513033766) (lf 117110136348821) (lf 117110136348821)) (lf 8412670172895966150788) (lf 3391789) (lf 98967723868206)) (node (lf 1351843) (lf 1540279456911376406) (lf 900806791725080606) (lf 16107798640)) (node (lf 1581231) (lf 15369543845) (lf 8855337958876459368472) (lf 127552476479496))) (node (node (node (lf 11610988683) (lf 114362497499206) (lf 11610988683) (lf 11610988683)) (lf 12953559221) (lf 140204310421687) (lf 12885426216)) (node (node (lf 87421443301511) (lf 108864805060676) (lf 87421443301511) (lf 87421443301511)) (lf 57730333745223) (lf 3473729) (lf 1008906384169156660)) (node (lf 56628540153895) (lf 14564368585) (lf 11678277678) (lf 1080987070233444438)) (node (lf 93089501971846011145191444) (lf 16577781927) (lf 1080962877085319220) (lf 6789140487533087719438)))) (node (node (node (node (lf 7158066364012550996100) (lf 127553416003606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7010591510958326464662) (lf 1080994218402152620) (lf 139653010391166)) (node (node (lf 1712271) (lf 8707610890496253411364) (lf 1712271) (lf 1712271)) (lf 17114325175) (lf 210015244697662) (lf 131956428636200)) (node (node (lf 48929945329673) (lf 8560262142076933308496) (lf 48929945329673) (lf 48929945329673)) (lf 1053954476615417994) (lf 3375473) (lf 13691699254)) (node (lf 7181017131) (lf 106994141370981130044981282) (lf 14362001475) (lf 8560027915313891016712))) (node (node (node (lf 1006706695) (lf 91270471270436) (lf 1006706695) (lf 1006706695)) (lf 11511056563710483300376) (lf 62129856913489) (lf 105563719991326)) (node (node (lf 117108257235091) (lf 130852890460196) (lf 117108257235091) (lf 117108257235091)) (lf 1614019) (lf 3178765) (lf 963882481986748460)) (node (lf 1288063580368977934) (lf 14295916691) (lf 10939990040) (lf 13691846728)) (node (lf 8707709974640019669132) (lf 7852564549) (lf 1008900884731887640) (lf 7674737322161552801800))) (node (node (node (lf 10268778629) (lf 118759604551736) (lf 10268778629) (lf 10268778629)) (lf 1548459) (lf 7852679221) (lf 11543085096)) (node (node (lf 7822230220957885309074) (lf 107764488110136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 963880284776317062) (lf 3391797) (lf 9371810776238875213870)) (node (lf 29140078370853) (lf 119311441649815) (lf 116559172583454) (lf 131956429389936)) (node (lf 1974465) (lf 7986864231) (lf 1080987066072694808) (lf 78074720927756))) (node (node (node (lf 11610988677) (lf 1622086) (lf 11610988677) (lf 11610988677)) (lf 12684992669) (lf 9372058511608756486326) (lf 13422362664)) (node (node (lf 118208171532435) (lf 8560262135479863541828) (lf 118208171532435) (lf 118208171532435)) (lf 57729796874309) (lf 3227973) (lf 7896107282434980642868)) (node (lf 1035923583015338118) (lf 1827027) (lf 12215148598) (lf 8559928836122088685576)) (node (lf 9002857885867424759972) (lf 16175145189) (lf 112163609083976) (lf 8560117990604973473806))))) (node (node (node (node (node (lf 1138821) (lf 101165002326036) (lf 1138821) (lf 1138821)) (lf 31339772698647) (lf 16040943819) (lf 1080973872201597000)) (node (node (lf 112710479093893) (lf 129756868477016) (lf 112710479093893) (lf 112710479093893)) (lf 4228309039) (lf 16443580633) (lf 1144024264971190312)) (node (node (lf 7896026205551489900690) (lf 130855037943876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 57730333810761) (lf 3244369) (lf 117659824472116)) (node (lf 57727112241189) (lf 17114603743) (lf 12885450816) (lf 101164197019656))) (node (node (node (lf 4630618117) (lf 7305793441184017317910) (lf 4630618117) (lf 4630618117)) (lf 35737953558581) (lf 69826572574767) (lf 918828892587130910)) (node (node (lf 114358739894408) (lf 7305793448880598712356) (lf 114358739894408) (lf 114358739894408)) (lf 1441187619047702584) (lf 140204243140798) (lf 918833291573231660)) (node (node (lf 101715094462601) (lf 134154378182736) (lf 101715094462601) (lf 101715094462601)) (lf 1062962225558880396) (lf 3449251) (lf 109964048269376)) (node (lf 59926403964965) (lf 1876131) (lf 17046986878) (lf 8707610875103090622472))) (node (node (node (lf 11208302727) (lf 129753378816036) (lf 11208302727) (lf 11208302727)) (lf 12953526453) (lf 1657386792527921232) (lf 1144026466142371870)) (node (node (lf 99516339658901) (lf 8560226090190170095654) (lf 99516339658901) (lf 99516339658901)) (lf 11953940559313576148996) (lf 3440927) (lf 15033794604)) (node (lf 122056462221454) (lf 134704470204565) (lf 1335452) (lf 131954818023496)) (node (lf 11142328850567594852366) (lf 15638241477) (lf 8855247886883911794712) (lf 7969930263337716285448))) (node (node (node (lf 13624254603) (lf 108864805060676) (lf 13624254603) (lf 13624254603)) (lf 1548349) (lf 2023543) (lf 963869282075574312)) (node (node (lf 17044108140551) (lf 129754720993336) (lf 17044108140551) (lf 17044108140551)) (lf 44535120453701) (lf 3211577) (lf 117659421818926)) (node (lf 810742502000967812) (lf 123709622509781) (lf 105564055535656) (lf 15034138710)) (node (lf 12148170899) (lf 16577798375) (lf 14228357160) (lf 7969876222341210996748)))) (node (node (node (node (lf 1138823) (lf 7305793440084505690132) (lf 1138823) (lf 1138823)) (lf 93696104730988573316399126) (lf 7584194667) (lf 14362574934)) (node (node (lf 11745222795) (lf 1900648) (lf 11745222795) (lf 11745222795)) (lf 8523341871) (lf 135256306679992) (lf 1835048)) (node (node (lf 1253401) (lf 114362497499206) (lf 1253401) (lf 1253401)) (lf 128107132035271) (lf 3318163) (lf 1008911881861595190)) (node (lf 31338833158153) (lf 17114587295) (lf 1671235) (lf 118756383326216))) (node (node (node (lf 13221568645) (lf 7674737329858134196246) (lf 13221568645) (lf 13221568645)) (lf 35737953558553) (lf 1080995317913796782) (lf 95668115193886)) (node (node (lf 12013723795) (lf 8560181053094384680996) (lf 12013723795) (lf 12013723795)) (lf 175926223028280) (lf 3187075) (lf 918839888643096620)) (node (node (lf 972861642219094152) (lf 129757942218856) (lf 972861642219094152) (lf 972861642219094152)) (lf 184725470322760) (lf 3416479) (lf 117660629778496)) (node (lf 11068532857727317475340) (lf 1892515) (lf 1080981569252753494) (lf 101164197019656))) (node (node (node (lf 13355835527) (lf 107763280150566) (lf 13355835527) (lf 13355835527)) (lf 516157) (lf 16175177961) (lf 139648580960286)) (node (node (lf 117110136316053) (lf 118758396592166) (lf 117110136316053) (lf 117110136316053)) (lf 7822338331541218279556) (lf 3309861) (lf 8855401020266358947884)) (node (lf 319523) (lf 1098997070629994644) (lf 139648916750462) (lf 9371909869724328706120)) (node (lf 131403384938639) (lf 15906676901) (lf 8855301930079440338968) (lf 8707836055084459556872))) (node (node (node (lf 147335430619140) (lf 129755526299716) (lf 147335430619140) (lf 147335430619140)) (lf 4094074925) (lf 17114783927) (lf 12214255656)) (node (node (lf 47832447049751) (lf 7969885260326791331908) (lf 47832447049751) (lf 47832447049751)) (lf 48933703852103) (lf 3350935) (lf 1008923975952810030)) (node (lf 8412526040113556504708) (lf 123709622493385) (lf 112161730093100) (lf 17047486590)) (node (lf 31339638579237) (lf 16040911047) (lf 11544002604) (lf 130851279847436)))) (node (node (node (node (lf 1204363) (lf 8560181044298291658772) (lf 1204363) (lf 1204363)) (lf 135802102669463) (lf 132507057873101) (lf 131955623690352)) (node (node (lf 783713206178758790) (lf 2015350) (lf 783713206178758790) (lf 783713206178758790)) (lf 17114341567) (lf 208914994790460) (lf 131955623329832)) (node (node (lf 48929945346057) (lf 127556637229126) (lf 48929945346057) (lf 48929945346057)) (lf 8560262142083443769480) (lf 3260771) (lf 7896107283534492270646)) (node (lf 10920940896786378440740) (lf 15101313240) (lf 139651668271230) (lf 1114120))) (node (node (node (lf 11074183301) (lf 127553416003606) (lf 11074183301) (lf 11074183301)) (lf 31339638497305) (lf 1974385) (lf 7379517371482252951582)) (node (node (lf 1243006692703223812) (lf 8707908128071660404772) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 106115624304824) (lf 3547567) (lf 7896107278036934131756)) (node (lf 10537304204) (lf 15101206729) (lf 3473791) (lf 1080980471687282752)) (node (lf 11611185293) (lf 8929278100447367282850) (lf 900803493189976088) (lf 8560172030501967134728))) (node (node (node (lf 40134926082057) (lf 1359910) (lf 40134926082057) (lf 40134926082057)) (lf 1414164371881738282) (lf 16577880243) (lf 1080987066475347998)) (node (node (lf 117110136283269) (lf 130853024677926) (lf 117110136283269) (lf 117110136283269)) (lf 12027736542807803314182) (lf 3457325) (lf 1008905284254859310)) (node (lf 1368227) (lf 119311441748167) (lf 112160789782558) (lf 17047322750)) (node (lf 1974447) (lf 7449944167) (lf 13691453464) (lf 8781713103371979554824))) (node (node (node (lf 112710479093899) (lf 118760544075846) (lf 112710479093899) (lf 112710479093899)) (lf 12953559197) (lf 140204310323415) (lf 123158187737128)) (node (node (lf 100615985504407) (lf 7969930296323065118788) (lf 100615985504407) (lf 100615985504407)) (lf 48933166964745) (lf 3522881) (lf 1008911881727377460)) (node (lf 88859811120685952352403462) (lf 14564368537) (lf 13087653934) (lf 9372026971011221946454)) (node (lf 93091568025198314593337380) (lf 15503777959) (lf 900819991501799478) (lf 8560027918612425900046)))) (node (node (node (node (lf 2483101701) (lf 129752439291926) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651925142) (lf 1080994218401956012) (lf 819741997224230942)) (node (node (lf 1155209) (lf 91270471270436) (lf 1155209) (lf 1155209)) (lf 12819226783) (lf 210015244632126) (lf 918829993038299180)) (node (node (lf 48932092846101) (lf 8707908152260916215888) (lf 48932092846101) (lf 48932092846101)) (lf 114912724082829) (lf 3457393) (lf 15033876534)) (node (lf 11611234443) (lf 1892581) (lf 1835171) (lf 8707601867903835865096))) (node (node (node (lf 1543626759) (lf 101166076067876) (lf 1543626759) (lf 1543626759)) (lf 101717107974297) (lf 62129722695761) (lf 109961766567966)) (node (node (lf 99516339626131) (lf 8560118003799113007142) (lf 99516339626131) (lf 99516339626131)) (lf 1630403) (lf 3244301) (lf 123158993928236)) (node (lf 157234323775510) (lf 14430134419) (lf 10201096216) (lf 963882483865796680)) (node (lf 1433647) (lf 7852564517) (lf 8855211858086892765208) (lf 7969885227341442498568))) (node (node (node (lf 13490135177) (lf 127555697705016) (lf 13490135177) (lf 13490135177)) (lf 1564851) (lf 7852564533) (lf 123156845396008)) (node (node (lf 7822230218758660702340) (lf 9002902921859335503928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1035937878814244998) (lf 3359031) (lf 109962840309806)) (node (lf 88255274378863047984037892) (lf 135804116066455) (lf 116558836293662) (lf 1144046260438679664)) (node (lf 131954281660588) (lf 7449927751) (lf 86871887904798) (lf 114358605185036))) (node (node (node (lf 13758472325) (lf 127557308317776) (lf 13758472325) (lf 13758472325)) (lf 4362592311) (lf 16577896681) (lf 116561654906920)) (node (node (lf 100615985488007) (lf 8707836088069808390212) (lf 100615985488007) (lf 100615985488007)) (lf 44535120437257) (lf 3293509) (lf 1008916279773954100)) (node (lf 1035927981061849222) (lf 1827019) (lf 12214362166) (lf 8707502788712033533960)) (node (lf 9002857885867424759956) (lf 15638241481) (lf 13423050824) (lf 101164599672846))))))
set_option maxRecDepth 524288 in
private def p12998 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63444e49d188da0e2c25349cf819204da22ac27b08a912361e8848c85630ac424e49cd810604da4e5c37b13490db61c2836d07290fd61fa817a93930a4424f49c786660e6a4e2c297056d11560638134815b02b422a82c289c3138425049c3848e0ada4e0c46f094d26fe13b899a937b020c27f49bb86f60e6a4dcc385073114ae1b889a482f305e429549b7850a12724dac33305c126ce1998392936308cc15449af884e127a4d6c37f064926ae19189a9879a0b4a4c4c387072d0fc61f8817a84fb09f44c449a7867a02c24d2c3390735268e1cd89938672264a4d0c38506da0e5a4cfc5170649267606781fe8a63109c298849e89b7136c0e2499b8526090c15b498d853e26324ccc387131d265e06a8138907f20fc3484995870a0dac1cb499386661d524c8c4690939262e1c2898a931f0dc41cb498d812a14d24c5c367072d0fae1f5817a85c30b841c14989810204ea4bec03702cd0c461e4816885bb014c16e42c986220b2211dc16103e608ea163c02902c2133c1634941809625021d8c04b12fa04320e7c04d039d0eae1d583b08897112c200498787a605a24c2c3e5080110ce1ea8432930700d416744e787aa00ec16a41a38812068a219c03b05a50d6e1ad835707050efe01c843282c307cc0b0430f87820b12027c3e9009d05861df81608477139c11d404f861e013a4bbc1e50532087a4aec37d072922ce231834e82db0f540b648af87aa05aa456c02d02cd13e613d8138839f073c27c48a987ea05f21a3c34705a9229e12e813a8c870a8c1c7814a8187030c05846378c6e190c07487168c6f03b407586368a670c94297c37f073114a613b81388a4b0a540a2452383ce02c20f4c1e90161145e1bf83948a0b011c28b4433868e10ca164c04905910c6e18d806a865f14141974521879a0b4228dc0730039146613d813a87ef0fdc45682f11165145e0e584f987e205f2277c4ef115a0b9c45444ef85f60bbc45343f7860e0bbc45741eb87ee07aa164c3e903d5058e0a6816282c305340b0417785720b220a7c14f02ed0b6615d82d889cb13e427244b189de12c225dc4ef0975134e29084d284af14bc12b44df8a66137a28ac51b0a49141e2918506800714a4001439d8a320e72276c517073912b628a839c84af13b412b4003895a000a258c4b10005256e1f7820292b301044bb43f386ce201a111c2bf0445013e15f804e82df05540b742c18582256a1a0c2bd12b90c7615e8958834705640d1417b82ae05ea170c2c1063905b60aa816c82d305540b4416b82aa05aa167c2bd059d0b5615e82d483d70afc170415b82b607aa161c2c30681059e0aa816685a30af416842cd857a0b32066c05101990d7e1f9835e839301340e4447b853a11ea4a8c2bd12a103c6078801c930301241ecc3ef0a1d08461088264862700bc18981288437011c03040cd82ae086c06642d787b20b5a0c0c05102ae086c0c0497f86860e0a1afc2bf00a60d7c17042df857e012416f497d802e025a4bdc387073113ae29984eb04ad0ec61d8842e8a13055c28442d3857a0b4a4bcc3a1085d07260e4895292ef0f7c16b417f82ae05fa4bac2a3071e05221dec37f06410b1e15c83bd058d142e02a850a90bb0cec1b04433857a10ca094c12910130114030422387e6012417042218442097c11141038012001408142db800a0412101c2bf05b5013e02782de8403080c12d8200900f0e141ca450980aa142208ec29d094d042e0858807023a2172085c11b02422022083c10b0022041a4b9c46f12a920fe4b9883f108a063c42f483f8326065441f49738f221e1c0c8878292e30554019816692df02ac06c442186f20e6a1b7c36f072901de00b80771291107e21083a1083d135e29084d682df0f540b7494384b214d61c4814a8a570a6410e442d873e0e8421641c79286071a0c0c3f50301149e10684e18a6a149c27044cb87120e520cfc159033e007216bc2bb05ad12e602c84cb0a5612e2282c5030a0925b615e8313005e0b4a4b5c14d099e058a4b4c2810551259e1368496858b0ae416245038a52140a0afc14d02bd259605580da92c70e3c15184a88a270a6c289496185960c8a23dc38b08f6129a4afc28901d204fa288c2810a2112ce1c382970951038625984c681bb037400480e092bb00e4167495b880e0c72261c527098525661e382cc82fb055c0be495782ae0fdc0be4955853a12924a9c15707d605f2288c26d0559139e28884e689d3146c274495187aa00ec16845118a56132a16ec2bf05b9143e15f82de8a170afc2854405880a10aa285c3f705bd03361fa817e8183034c060801c817b02f4066801c85c70afc17144bf8a4612fa284c3f702fd135629784d4896712cc28444e38a16144427144ff84ee04ea267c4ff0a1e133a298c4430a3f14c4299851c896b12d428f494f82b2056c13244d189a214a427d44dd8a5e13724a6c2c105860e0a4a5c27b018e04e24a4c13b026e09ec06f4947838e09541064945819e04ca289c0f7029110ce1e882d2886310c41d4843289ef14e415484b7896e13da257c4af0a260e724a1c49f0a6e136e29084da89b314cc26c49418156007249fc33b069914b6297852c927b13c4262c533098924ee299853092730ab4158c5310a6613c2044c08904fa04ea157c0c90271093e158824f055d24de117827f055d) (ReplayFast.packedGroup 6 0xf0c1fe83c907fe120c23f8481002203643ad84cd0ee5036627481d5058e1ea43a040bd831e1eea015c02b0f42060c3d7402b940e1eec0f582e90f89004626783c707860ff41e483ff074e0e94241847f0902029405e801107361dca008c34f00560184008809f0ffa13fc06c40bd814a016c04d809f06521d6c1a780bd070201ac130825d056d0e061c08348899f04641e383c30792120c3fa88990cbe133c3ec48998fea0f1c1e1848108262262458c029047a058c0c181f311b1226e37b88c50306238244cc1d9099a1b1a41cc02903e6222a3d4c7a90606063e455818f11b91fd641c87f48f531eec3d087af05d2060c3e289570f5120e62098838908f210c47d88470052222e4b58176908f210c49381f311c520e60ec86ba8feb0f0c449469d91ce22ec0c188d48cbf22ec0c788e689d3239445a818f0fa1133e04f80a5065104661e383c309021a2408c84cd86661fd206dc01101b50466240847f09060ffc1e483c3078e0a941dc84cd09d2046420984ce89d3058448044cf83b2197a08ac2ed022a24541af8834899b0ff434e42c786920e0419080a3064d058645a892d11ca00a40b0823d899e05da08cc93511ce22ec48281f300520b1c1748161123213341af84e91072046411e47fd84ea0cf415b469b8b761a5c1b2834906761a6a3fac3bd07251f1e1a4837d072d1bde45882e911550fa61f4820288af1bdc22b43bf83fa0efc0fd47b5849227f23d5c28313c51e8e3ce87b50f461f3219ec25f04b207f2061c33d018510ce21981b706511e763ce88fd05da24423d1c2eb0f7d1e7617c830511dd1e6e13687a2878b0f141e481fc8ef30b3c13d80d1006a04d233bc2490265030e0f380c28ce30a0c156465990aa222c0c388468323242c48e82f90f8d062e1e682cc831306240c58659030e064c0c8418b831206540c581908cb31e6c0c688988313062432c8183031e064232cc8bf030a1eaa0c4c8a3113606243ce4479929e11e4132428d810604ea09ec28d0279082e14282830cb107064b88328827b131426f84eb027a070410546698676279a31dc1e10eb917662ec863a82b7056c1324229845219c433482270ced08661518a0313a204220adc21902b51bde3bc81950ded115e3fa87fd03261de20adc0af08ae056a043c0c5010d264627b8990933b118c4ce452781de149a0d1c28b034527c626e81f48da71a740ae86d290bb0574425444182ba1b1a1edc3db07c21102043c087026d1b5e36b82270db11d760cc826f04ad1afe296849703e3135412b81f1035907be0cc827309aa095c0f789fa8ca31afc3ae45d98ca21762155c227055508ae236885c841b08ac10649df852227ca270c1e103ed083e14584e1041d10ae1d783b30855073605981cc93831dbc37484270ed921761b4885c83ff131449d81ff1392022c21181d08fef03dc2dc4799927a0a22387c2890c31073622d879880d307340344527851611a429389908def063c3fb46f5889a258a144c28913e112ae1fa83f1095505b601d816c845308a437a82330e1d08a6114822d0ded251e1bf8322927f09ac0d640db800a036a454c291027d07fe1488140805b07fc01681fa909b0f0c4ef465181da03a432843cb87961072250c4f7093d07fe0fd81ff02d5068e23484a081ff03fc07d801c80d301a40d147a584d60ab21e9c29d138107fe0fd83d303fd1e8e14282ac835706640d5479986d224fa0c8c7a30f3206443d24785898622a410f44c794121e1c426818d10bd05e607c81788247048c263420990ae0824432477d85d61ef2261c1e50439048e261812280970524025814a8ef7251c3d447798ef21dec0c8877c8f071e0c0c7818910791e0e3c281830f052826504818b03121e42504c853032a1e12503c8c10f52063c44f4a05808e05fa501c46f0781251e3d081870fa90e3e1c78963078205240a5842308ce038c0458946940309ac2f849ff886222524fec463019e0802230c2610379059613c816508c207f2078c0f501e127ee2098199035927e649e813e92f30e3c2894725873e25e231dc5cb0e4a03ac31d49f783fa07fc01b816a8d7f104c35f447983ce007223ac47908e927d6141827f0c750136026817e93e70aac4af49e1878227844b1447588ea0eda4f7c37513dd0a7e14f81d0932f09ec4cb49f181de04fa4f7c2cb069d27b6209889283f307e40de49eb851e14c203bc00700ed26be14789ae93230a2c4c8430f80520c3a4f4c2950a690abe13b82ae868f0f441a348af807622ba0f5c05503d505be01d816e93cf0a44262893b08aa04fc23380e306c10dce1c48373072d127609c813b00ca030222ac291093904761c3811c8103020422a49e58106273a4f1c0eb027d0f061c782a3094d0d1e01c8346858b0f0401482c482bf00a41e0815e858b0b14267815e87770eec16241bb848209240834033806606ea1e7c097014d06ee1e781bb02d527861f6842e93bf10044eec3a9083912e61e080290972057a4edc005012d0aae49e82aa92af01544ab44d7835a135c27a49d9878610024b7c03912dd275e4b582c493ab0a0c15549d3879a0f2c1a448b3880e0e0a06bc0d71165040607e8101003903de14d80f7028906c614d80ff028906be0d88251035d23e647c87c905da243245bc37f064a0c8c01c89a886b30d641c140c7818e08023cfc79f116e)) (q (ReplayFast.packedGroup 6 0x59617587d482c71eac49e89d482c30be43d9415f85da1e4206bc2951385031e3cb818510ad007e13a824713890056119824e801b0e6c19b858b01ae02940068015057e0ba417d8874802b0afc15e800d003e21a2006c0d7057e0af400680c711de244405282fd1215003600683a5002a05ac17283ad03b6100200ac2bf10ee035c15e8015018f02940af401585ca0eb41d28401002a076c2b9401585ca0e941d6840101ae029406b8015057a05840eb809b013e1134227895302c606a406341638fd60b9c3f34161857e0af4277884282bf057c47b82eb1239057e17882e711f9053e3ce82f7061a0c0c478413d85d20bd43db40d781ae04f417b82e9057a1e220a6c3010f8104f606b813d057e0af41818866827b0afc3c540d7857e0af4435887705da1e3a06ac58b01aa0afc43e813d05d2035c444413d857e0af443982e710f90486182877c822b05440a9825681af035c44140d9866e0e6a06bc3911299035615e8872818f23344948803038615da05ec213042101563a484270e8d013e1f2844a809b0d7416e404180820b5a024c77b0326063441e4047850609a40f082a7027a13c2022c297094d010e1c48295029100ae01587c511ea0c0c48a402b80561f44176890080570ba417b87ba8053020c19440258aca159c11385628043120c432401f85de23d2008c3c70902007c4808481003e1f44240848307fe004400f88e5004a0f2423f802105da22d408a892d0476081406b401f804a004402283c707860f241ff83b9090611fc00f87d90606241200fc02905ee0c0c46e812111ea2424455835f003e20b411d8205040e1424461402988261e843dd815f005208f2012c011078e0f241ff848307ce12040268025017a13a418182e900561e842388183140e1f1402a817e804b120423f83c3078e0094480804d008a0f241dc88b5125a24ac01481f30826222a012c04d008a0f1c1e483b9090611fc1f380470826010c48488ab0cbe060c46181c9013e14140668a0510021fa4483882d08e200fc01282c902c623d4264835307be140c16c4043808a011c209804d00220f1c1e483ff0772120c23f83e709020bec1748847018e11c4502889b1162227c1af80490142013c1ec87e30ff6209402188bd004e081c0e183e102ee13440a740c785d20ee416484cf1072246a023c011078e0f0c1e4848307ce241434e82e9008e05fc48c8471059101360f58011808a00441e383c307920ffc1dc848308fe031c39380d5009a19940b0822d0de5013606a847f09060ffc1e483c3078e0044022872704da0ee423380d90466013446e88eb11ce229414282b908ba103c0a689b1061e13c427d893b095e109424d40d98cda089c46e88e7114a104c162404d81aa01141f3847f09060ffc1e483c3078e004439383b90466237447588e7114a0ae422e840f029a0c3c27d8503095e0134460817502ca0d4406c404d809a14241fa87ff11c2072c4ac88e882cb06141f187af0592238206ac48108fe0ffc1e183c708de03543a682c70e850356240847f09060ffc1e483c3078e004402280c70e4e0a1423386fb04da26dc29c84b7136219fc3e38682818f1c9c0f683b9018e05840b280d5047217240f281fd04f616ca06ac4670cda11bc06a868682cb08b411785b682c3237447388a5082600a44eb40c7818e1ed430040d981b211c4237874e81b31c5c236871a81ab0a14158879a808b00441fe83c907fe120c23f818f01aa0114342872b047217540638606808b0f1c022887281af24541af8509106a081c4674045831e0f1c1fe83c908fe12040b082fb05d20c0c02286970f6a1a6a022c48108fe120c1ff83c907fa0f1c008818f01aa011411680d90e461ed406b40d988fe120c1ff83c9031e11c40f281fd01b2243c05287c482c311fc24183c907fa063c0b080c70f6a185a0b0c48108fe120c1ff83c907fa0f0c1e38011031e035402283b90402035c23881e502ca058411c85bf099e24ac0d484e9013e1fb2100c22d045e16ea06bc67304721732022c33d0cf21cdc3da80d70b9e015c118871108e21ce41b287d100c2011402384c281ab07ac1ff83fd01aa1d2a0f5c48307fe0f1c24081ea81ab12041e3818f01ae11fc24183c9040203543da83ff07fa239446e860705d20c0c47087af0092018210ec4f7136d063e240847f07fa0f1c008818f0df219ac10e8327069e08e42e380c90be90c9e240847f078e08741c083fd07fe063c38084830786239446e82fb0606238c3d780a1064e1c1210ec3fd0e16063e23f848307fe0ff41e18011031e1a14395823311d6125411988e6831f120423f83fd078e00440c7821d0bd5197e46e81f3115517ae3e3873a843b120424183ff078e087411981eb91ca0f9c0f5421d89020f1c24183ff07fa00441f38679043a197c33982270bd5197e240848307fe0f1c1f38471099e07cc2f5c8e503d707ac46e44cf878e0f2445a88ab0dee0c0c16487a0843b0ff4008867909020f1c23f834f043a08d42dd80c90bd508761e3848308fe08720c7c3fd031e1a5a10ec8db0902120c47282e9060608720c7c3fd00221cdc240848307fa0f1c00883ff031e0f9c11988e503d70ba418181ea843b11fc24183ff07ce237c16f87ac83d71ebc16f88e0831f1cdc11988dc82331b4c38640d984b2096c1af81eb043900462678119078e) (ReplayFast.packedGroup 6 0x138c1aa41ff83fe1524157859a83ff0a440e582e5057614fc2cd85490b1203ac13b836506aa265c4cd850d0af615fc272820c839726542ce41c78666132a070c0e10b0d06a61c282c081c306a40704019810e00620d4c37b038e0e6a070c53f039603840e389b90352156a070c2d901c215120e5c1c706c6201c17281ca81c314fc17280e1038e26e40e5c58906ca1672070c1c71372072c1b889a5099603840e3839506fa09f417282bb0106267c4e9841d0752080c43b41cb838e26e40e581ff01c3164c070855683ff071c1728083139a22dc15841cb8386071e199858e83531674070c1a901c21eaa0e1c389073106a615d80eb06a906860d0890305da245a0d0c30505f223d20c3c4450a3e27220c2c85910be0bac42d418381e2229c035417f8712031c0a4417784d60aa20abc1a100d5055628e893b093d002e005833c8203002c12b40ff80160b22018c00b006103c600581ca801b002c00640c7801603fa060c00b01e1025e005823c8057002c08040258016030200ec00b0475006e005801c80330e541bf89e5010626ac1704013851e071a005c56b0016076c2b8800b02ee004c00d836f0036002c0eb83b3075e026c32184350049004e00d800b03ae004c00c809703061fcc0ab8185013e060c0058155018e1134015817e82af060c00d815710a906160c1800b03ae004c00c80970036055c42a801b0016061c22681a9030a1dfc01587d68353055c0aa889d0ff200ac45c418782ae055406f4183801605de227838a818f006c06340df8f3e037c46881850fa5037e0c981870f4d031e0ab81550cb1006e005801b018e11341c540c78016076c0aa88bd06c2027c17187ee8037031c04d80df013e103400581db02aa05dc3ee801b0ae105de00581db02ae00ac1a7857081bf055c0aa889f0ff600ae00581d70385008613d828c80170ecc1d783a702ae055400581d503b210bc2d280210ad601241b0841d08020dbc06f843b066205dc42140218b4a0ecc1d7800b03aa10bc0ec83a7013610740128021063d00960ab8933100a070c46a4021801607640ab8155004a0acc149802b04120cbc010884a804b002c0ab8155129e0ad4432884b0306215a00dc80503521fea005c5a500360094005859e82b3257c49e893680370ebc1d3856b018e08841c5400b8a8e0e1c005801b0732262405182fb026e0d0c4a440258b4e161414280250856055c0ac838f084e14f42ba81d3053e15c42ac826b0f4a084427881ff0af90e3e2158894804b167c012894b0a8d0a7e0ab8159012a0a7a144c26905110e2e0ab81551096223c0c3885686df055c0aa88d5117606143ec436182ae055446b88bd030a1f6a1a7c1a90fc90c7e2098560818f055c0aa80c685830cec1b38360806f22bc01b834e807f0fc41fa84a2800702a401f800280cf019c18f82c086db0024002810886bf0a0c4fc87a486bb09b426284f1055907ce13481f281af09d406b413d85ee04f2090c2fd024109be143838e83e309bc0f841b9837210ca1a9c9970ef10d26124899c867b0e2c16484a68043061c0c18021111d0aae0f0852685130a0c155828883fb09040fe432f82ae215a193c45f08ba0e72171c1a90ae10b86199899e85870ce44bd42098412225a015c02b0ad9037e06f856e85730cdc1b7422180be100206fc4130b2900ae2098582804b088401283af074e055c00580130036055417280610a8e09dc1468529132a0b4406f82e306e226940158401009215a2110c585004a002c00d85470442037c4e685908443151c1b883b3074e09f44d2841d044227b42b8422186e2151c4c4857904da00942a085b1044208d40f989d50b5e13c41c286688443002c00d802504420dc406f836b076a006c16183b3003227342ae838905c1088611083330b190a961bc82d28443132c2ac404980921dec4298185108900964dd800b066e0e9c19982d1075e004c2878299004a0dec0158568804b0094110824b0b0908861108299814a26ea110c9cb075e0e9c0ab81550312100419b89ba804b00942ac83730b31009615c84f1098a24ec14c8579054a0dec11980251312153c2d689e50b2d009611281571152115407184670442009214cc865048a0a642a389e50b190a6627884c50b020a242c885ab06660db2106c469041907fe14c81fe861f0dc41c942fb876600641c889b485cb0de406c422b871608aa16ec36b1349070e0e18574841b0784106425784ae255216dc13d0f610b661c482b085af0dec4c4403184ee04ec0188138859311dc239823a8063010c01889e8808b0e1c02242c7869a25bc1a442c58716128a032c387086100c6032803100190afe0a5825902750476237811c857b0ca40b78842857309b433842b186660e62006c00d12810a56006847881ff003407f40f1801a03c212bc00d08e908f6006849c8203003408040c1801a03020cfc00d033d08ee00683b6803b003400e4231871611b4251404185e20cbc020422d805e0b3a109c6a708261c12108c22f13bd081e3ae84f284031dac37384270ed1015602a86de83e708d40b1401187ce004420041eb82ba06ba0e5c00d00f6146a0e4c00905b5003600685a281ab0e1c251400d801a0de406a418f853a12a2063c0c7109505fe3f08849035222420bbc7cb030a232a0bac2f106161ec20b2c7bb02ca1f120b5c2830f49))) (q (q (ReplayFast.packedGroup 6 0x4fc0a0868f0d8e137426a8413000607c2036c75302321dcc4f285dd03820cec1b482a11095005600a80418ea600a60448610802b003400a80288007066c001401584d2094c141862d0c4a195c0d180150826135a014c753001a00a43b68041008f041411985e9019a1a52020c269055a13cc26e84d50ea6011c31680410c49011e13482ad09e21314023806d0d96279409f85bd01c607cc11586cc80db09a415684f3022a137426a84f1098a11bc14e835f0826038c0f88141033601b400186950b7208ac0f9869880070acc0f5802300060b22036c245043e096c146404784d21b1c1af80470c2a051417d404784d20ab4279811509ba135427884c506be104c2f481f1056607ac0a0819b0046000c05484c1016d00a601482290ea6074c4fa8269055213c404484c50be6178c16d85f90c2a0514023402993ea09a411482a909e213143a980290c5a1b2c10785bd13ca17c2014c00d13ea09a411482a909e6137426a80290c4a195c020c1a3082606bc15985e300da0102014c7530eda104c1af80e300521c842fc822b13ca1762014c0e313ea09a415484f309ba13543a9802904561a5430a82b30106010605981368053054c3a9828f051203ec4f28770801b1c2439881db0d8e03a4020868f04da075c3a983350466057417c84f309aa00a40cc81ad081a1dbc137871f01ee0034308402983ae09b411982f909e613740ae86f10dd600a436c80250be500a60f082c101a21382006c29b0106009401489cd135a01dc01c8149001a052a07bc51301ee02644d640e98e621a3c0ed86c70466010410581d703b609b417c84f509a613cc26a84f109b21d4c19a843702ba03a40cc81ab03e201b42068411082a0af408081150eba078c1968507047904060b981c507ae065a074c1d70dd103460fa81cd0ddd010638480410d1d03364f285b880831d4c06680410e61033619a81db12ea0d0c1e0833f0dea03340b78048808303a40ed81010d8e11ec14e8753066a076c0b7823304da057445283270082034427984d5035601b44d684a7095208542268048808308cc0eb86330dde07cc02085c2820303a411981db08821d4c19a81db02de075c452824d03f2113421483f10092017c16f812d0352062a074c23303b6075c3a984190892105c080840d04620c7c31686cb0be203a44f285bc8463075c118404183ae0cd40ed83d312e6091422689ad01320102118c2310c650c7e138815d033206b426a831e8463075c22489730db2075c224823105121bba0adc009000a0432034c06902b50d0e04d8642867f11244b14041886e062422b89570882010217ac7c903220bd43de41a3834618b2082c709046a1cc2029c05302090cf61d5872508c901060208842800f001c00283ce865f001c4ed41f988a2122424183fb07fa1294251825f04c20df41bf845903f1070632b81f30ee906a61fb884283171ae437f87190dc206a439440419146010445040f1831603c20b7c16f03810c9e456884a863f13cc068431b8dd205c434740ff853603fa17dc5e302c6186217cc2a912d20a1437842c594020b1437442e38c3a059c2f942db8e1e17e207dc5db01f6172a164c4bd00dd0b160b3876e851f1c240f98766841f257c35640e98d4a1ab407480468347057431240ef851e03bc23481a3041e14dc12a84da85830a144c841ff848a07fc09842bb80b6006a113c3770492017c4a242098176032c00d41538bc618642f885f90f3205aa0a8c15102a613aa09ac96909e2136426f8134840f0e244c741bd81660aca0d4c281044e078410380d081f70a242e240f189ce06f2056c7a3029e0b6a033c045070e12cc27f80ad072e25ec033835881db038c0d440c781da03ac31c403d807a12e204bc275133500960d880fb011a025c104802504b601ec07880c7134d0ace134815d127e09540fa42af850a0a0c3234093850a1e92047c08f0126006a150c8af12fa0d2a137c28f0c75068613c81a082ff0a6c0bf4135854609ba023c227008d03f61408285050618d2068c26b12d100ae1c680fd01a201ec039820d0056051a068c38d01fa034410682be81a309ec068813484c7109c399411f805e0b52085c10b0f021e1c08f878e833f248421c892282bf067c175815e833f21e4182878a80f3067c03c801a83f3102c00e41a184c607e20cfc19f0035058647c812102c223b20b2c1a102c9067e0cf831a848309044bb4013884e004a14fc4130d790386235845f01c102c6058801a85230a141418654847711ac070c5150475000e070800285170384193425781c212c211ec0e1095908ee07084ec844303842574117822e208a0f8c52d03e2259a0e5c239046a199a056c52909fe0e1c259804512f6262403381cb015a0e0a0b3c285127226ba01bc167130e00da0a2c0e3045503fe0638144801703fc00582c505420fbc21740f585960cc41c08322810f27340418087017203d2108c199002503f619f80fd017e148a0ffc0f301f203c207ac13b04b208340a282bf01ea07fc060420d8122023400d40fb83620a6c0a2814b01f60dfc0788183041106c604881b08413009409b41ff86fe060a070c5a101c2166c4cc85a883970e4429484ff0966019c4bf40e181c2072c1c48031131e152a0e5c1cb05ca0aec0ff85550abe150c4cb8277055e15444cd853b0aa60d94076828b041a) (ReplayFast.packedGroup 6 0x1c941d580a5009e000c13e8085005e007401d404d836606d405e83f080770cdc199873c803b0c140af830112b60fbc3c7835b080e0072017c04f0f221cf4181815f110a256c1ec804d06ce036c03c4011802e0e1c0ed8881014a0ccc19b87950e7a0c1444680110945005e0e981db13fd0016002839b06f20dc40028017013e00bc05d82ce802f001400b81d306e2033c1678983000d001601d833706662544052827d03a60dc416682cf063a001201dc0a5010a0404199833712a2028c0528017010a09f4001803b0a420b3c16883d1072e262c1be8107069a0b1c0d0827903f900ee01c81c90206042c10b898b059a0c74246401780060e2401d80a3013a0ccc19b8535028e250c4a88261021a0a6c00b852113160db201dc07507120c3c16c803b04fa074c1cd84210252122c16682cf000b0e7c002817d01ad01d616c803b071202141878091079a01f403a808d021a14d2048c11f05aa0b3401c8379021501f61c4830f007609f40e9839f078e01f40d8817f02fa00bc093407d879a00ec1c480850006024403e8039005e0434085814906d60db2048c389061e0b6421082ce80770e240db81b3036a0f5401d816d099604a4053808d0122083414a814301860a92042c0030bae0ccc04281110a5e0c8a088c00302420442094c09b0626051a090c2d90bad044600185d703a60444199808502320e6a08dc1cf0a0a029a08cc37106f225b400382d28223000c2eb8333010a106c299410d84b2118207bc1c9025103360668161024205d206bc0490bcd034640f87930222203203cc81d0222202a02fc83310620b9c415400989220044249400381a2000c06c80090005010e3ab84270dc500260e9805f001203440218751066602144cf8079014e0cbc4d440d186f6000a067c333010a0b64053832f017503360b080cd05fe0b9c3e040cd8f6e0bcc4784081926624c421f89248007000c040861080130ddc00440c9819a034436e40098012033c06480fa8013002407b80a30736035a07bc00900be074c07b8119066e04cc09783f3014e09141d840f78012035e11380028013035c004800501ee017c099812f06e609144c5810c81af035c07bc00300be19da06bc39706fa0d341a583d1138e0b4205dc2b1135a0dfc4d54079928e26ca02fc2990ea6000c13c809b014a017c02e805b00f202ec0f3824903f60d240dc40af929600842eb408b850a0872030c0030ea600843084043808601844a5861080c3000c021c37b0086250c1cd80a3027603da025c4270ec9010e04e84ca80271d1401287270096004c3a28043022e175a025c74500260474389810f0e8a038c009897507120a8c025898d086e08bc25489e104321024057826504ce04d2009c7450712010c00985d706660c3c2e9401380c2022c3a280e3084e0a0413684a101ae0184045874501c6109c0098281071208bc355841302aa110c195830f0e29035e030801301ae08bc11c866c81af1d1413e80610116004c2fb826d0582180c1b581c70bf9022e3a282d90e85004e03087490e8a0a6c29a808b01c6004c128816680c31d14012872680871d141bd81c70e79009601289e9013a26e2012c9e90122010c4c68389086e046c259804503b227841f6818107420b9406b898f067a05a4200802506f6092c249402581ae0094501836d00c200ac15a81278312179a08dc9e9011600ac071820703b21d9421382110bdd038e10380e282330e2415c4117866625ea071c98d0dc9031e36485ef018e00844cb80e3022e26343514117883e194444940e384da059a063c5ef018e09ec1468626818f17bc13686c9050a0ab4136816704f60a1427884c5127604fc4db80e308ce045c120894b051a1af406385d6822f0a3434f4109873e277207fc81b1076044c47440c18d82104c3af4051882617b2018c4130c4d00ae02880310056000a03dc8610f26046c406405181fe014408b852480a313fc039807b03b226f401880c1022e190c29480ab021201440ea81dd08622704328841f11a60c6c38f4117813213fa07fc277027601ec039809901fd045607d824c8047049c01140ed88ce03b2082c81110320bac40a41018f2e045c44440fb800603de304837b138d03d620986ae801b0cc400640f192e225f409b40e981e607a2068c2630e69033613186da802f260c078400f801e005c0c140198666006205bc233056502c6023862e815b08cc0de40a9853e1b3a04ac28301130d743d540878f4602b40a7813d029901de179891080df0f144fb406d87460e7c23e406980ba0aea023c64f084e1932014c26b0bdd009615189630782190c03489748047017409580b08007000c3a989bd0c21005613886be8007000c398400d86ea0b2c00689608007000c384400d86320ca41e580f480071d4c0148003001a00541198235004602543fb8228804708d43a98023010e170c2ee80250b79008e2f8861b046a008c012c2810a2207bc27940238dae170c4bc82c4802b000c0068753002a021c432824d004a1d8a00ac61b0d8e093c279852d09ea12d426984dd09aa09a420984970bd2153430a845b08ba117c0ae82b303d606b40598023033a066c4f7806f0c0a12f41fc822107b6065a001c0150006074c3a9800d011209a4171876c8007000c023875280070034308806d0c9600541058269055a13cc08a84f1098a)) (q (ReplayFast.packedGroup 6 0xe7c1e38017048620fa00bc17b00921a42003c00303ba1d52001c01900da009401581dd00c207540008007014a0ccc20f8031002e019421880030e4a0a5c08e801f095605a406f861e802f009401a400780320094030802b03ba0754000839b0a5e001c04f8043083e00c4023806105ca001c1cd837103aa0094297809f008608b44dd85d70002077420f84ff1372009c2188045023a007c01e400780c20e6c1b8852f1372009417281dd03aa0004003841f006e01fc021400780c214bc4dc8019004a0b9401581dd03aa000400383210062011c00b895b004d011e00180358966011c4484007804a019c01a800680cf0e6c1b882e5059e0b4c08b842d00cd0066012806105ca07740ea800100320ccc08b82b113720e6c297843106e2010c04f807f006e0ef41698067878e009a01bc109109a26a401b404386660c8c19283cd0231006603082e5005607740ea800100ce1d5c213843100320cac0408071030d00660ee806703aa10c4000841f00c20e6c00c848b004d006600080610056077420f80670eae0754218839b00de26e4213802505ca0214240831100320fac02182770276027c040878310c5010e0128061137226ec00081dd05ca019c3ab839b0056107c0ea843100de02142408019020e0dc42eb842701ba03fa00cc37113760a4c4df899b0032096c021821e810b00040ee841f00ce0754218802680df09d412382b704be009c243806e8033175c20f80dd0032090c083805101a1006620f807b005e084c00c82370f5d019e03084b303aa04741c382970956007c4cc8067009e0114036802505ca077400080030e4a05a41668085014a26ec1cd85d7007b121401e4085883e0214024802e810b037c337406d809e01b2040c427083e00bc499406d80da0094000862900da00943118061004a01b42098205005605c4040832b07360dc4324408180c20b94038808100c20b940ee81d50002107c084884d066605ec463408180e200940ea8081014613fc2f04081923e0fac464406d80da018401580010d8a104c3b0837113320e6c3b5832b13d501b6015828700c20004040817100da0184042839b06e21d94033860c810b0184199875113321d5a040c68d0cba0dc44cc841307361a4c195853080db109c07740378406005a015c04f03aa1b9c03081d5005626ec19986e2805707542e0806105ca0754031802b0cc2018403681d500021b9436a837102ba00dc45a406d83aa0004350402b8102009403082e503aa000413a8097048e007c0158107056e097c03684630cc601c431880eb106d01b6036848e810301840ee81d513460dc4376406d80da27da015c1d503ba018413a800105ca091c15b884d04be01bc0158487099a1b8a03ec37106f226a2019c8af064200cc1914079927613144f188a908aa1b0c07686c480ef0cac19b8071088d01d613985ee80e7023c0ab400b825604e412d8137025a0284039895d00150046181801080e30fe4008406386ca004202fc2f700210166176801080af0ba40084003889a000a012c02500c101560718060809f2654030404d80621912020c1330216175a015c8af077d006602b8010800b0c5c0028010802f0c5406680108027021c008c5ff002226f400880170e8a07744c989bb0baa00ac0338995002500460088726802f09f421b841f1126104c359401383aa26fc2188055020e18dc41040118e8a17fc008837b00321cf2008c5d10e8a005c4ca85ff04fa004c31f86b5002205aa00bc0170e8a0b743a340178e8e1d144d28747002e1d1419c874506e2070c3204017802e01042e840178e8a0dc400b867e80831d144e58746802f17fc13e804103da03c40f9885d002d010602682390081013613681630dfa008439f40418d0209b40b18665004202bc11c867a807b037408382230c0200f4020811303090106020810480970dfc1cb404383922022020c041102e0b9c409404185e2010201ec03d106620a4175882e80830bf44074023932a256a00bc60304fa1ada008c4f109e6131426a84dd0f56180c39f827d139a1adc01080b308261bf405b86808017016c0114005800a004400580170f7d00fe1998329068a0b8201ec05f05fa0bc4413403b82ba27c2017c7550826196a013c081033e10ec21e892e803b00040ef401780220bc43e64011800a002c18382ef0f81002e185830900ed001617a8191061a0bdc486400180820004211800512c600141c4800104fa076c4c786130096038a002c1d303b60214000800b002202c40ec80c901fa08e400b839b0666001200bc36306f20dac02a820100ae03ac09189e28023002c000842303a60e1c0c780d5007e25ec4c480a509021214263400b8002076c005842312c61a4407184270d25002e0ec81d303b60004042800b0cea03f40588005066626e4044820080170e1c1588688800b010c3aa40038e4a0b944c24001802e0004195897a8003005c1c3800503b6074c000887110d21c940528337009e1e2443680030cfa0c340b2886b12b60d5c459800a8007064c0ca818d10822164026884e80030044001842103a6076c3928001130a21fa000c001060a0bac3c6898110e900060d2801d0fbe046c0138851077613f428084bf097601c400080630fe2026c3c6818d00b100760d2809f036e02643c688430fe2064c01e400380220ccc19b81d303b6) (q (ReplayFast.packedGroup 5 0x1eac06384c509e2024a00bc0450012003400f80630002107c0518519002e221a00fc00d0042002c0048001006a1eac014801e803701841c382b10002003420f801b06a2001c004810f00c20474083800b01d600cc40f401b80c21464051897a801b000c00e80090016018404a83510036004c1b88023112600160078009021e000420f8109000a0a3404189cd001a101404d825904ba034c10d81d080470184206803101060b82002c06106e2000420f81090666020c0068004803f1314278867080370004004800b00ea00d40b18239046a1792009c0030e59002e00385e1000e00040058013009a006c24c801f0ea9006e0038649000e003c327401380220182002c9d904060012007c99900c10026030800f06f6018400485b500230ccc4e68083004d003e03089c70011002e00380030c7900262eb80090022002c07d80610006004c09d81370056096c06289cb048a00740bc808f0036012c007401383fe018404d809f014a017402d813b0056145c00d825d00d5004600480610bae00441bd805b014a027c04d80610002257428b801300d208240744013847e0794035815704c2097401681250f0900462eb8009047e002c098804101f203cc0658209008a000c03080a3067200740258072801700f42eb400980c2175c1bd800900c2175c02380af008a0cdc0518339013a018409b813b04ba099c12c8001083e273c1a080b3001608940038003003a0b5c00989a107d2004438e8031009a00bc10980c103c209fc155803b0551004e03080130a16008c0e8403b815200ec27940478012175c0018249022901161cd806080870364030403d86f6018201cc79310de016443d40118682004201bc4130d75005e0008032802300443e187cf00ae1ee2008c01111fe017c4794011802201644894009809e175c0308009014626ea004c5d7002e0022015c0b9026d005e14c8060801301842eb800706f604c40ad80031396007402080ab011e029c19b806106f601044e58009068e00aa003c037000e005c309400780c2001c0e1403780c20ce40e14017802e015201ac0030bf500ce028860a8063000c00080f50d62104c3aa402b90e622240088796804f0e64297839b135a0c8c01c807c804b0a2c05a8256803f005c00086bb00aa0abc00f8689004a08cc381402580c205dc27984f509aa137429684b512ce01dc22d875106e225741a680ad0e05007e030827b132e02bc09d80a31372006411c868a803309b43ac81630c91005e21b8003037e0072003c0610712028c04e82be8007077403081d500020b940018993134626e42978371000e0b640198043013e01fc01b832105a6) (ReplayFast.packedGroup 4 0x2c027860f00220034027800b0012001c0008061132e09b4001862b0d520a0c11a82a709e21af400980790da1000e008800d132e013c00580090396003c21b8061002a003404189cd007e013c0068003000a007200ac00f086e000420f80371125004e08b8060801f0034007800d132e013c0058707009e001c008800b052201840068015002614ac329401580c20034027800b0a561dda009c011049e13cc26e84f112761314136800b0012056404588a91392054407280e707ba004c2018415002a13ac0f1823a802b09540cd81a703ee00940fa40138a5a005424b819d08a60382008c00b0006013c397400d8016013c3b0400b8012003400982390016018400887ab098a13c43cd82c30d250046004800d002608e403080070bbe00443104013801200341368163000e1784004800d000e0184005852b06a2004400c400d80260184295800b86a20024000800b001a006c00f80210046018400b837906e20004006801f083e002400580eb06a2001c013810f103e07240dd896500f5009e004810f000e13e41a980bf103e014c01c402380c2005c1bc8001003e107c004800b01d60d440878007004603dc40f40178086005a011c01f00360034005835100120004010c0310182)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12998 : (runProg 6 (evenMask 217) (s12998,get4 s12998 0) p12998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s12998 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7136 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1357,(R Z2677 u84 84),(R (R Z5150 u14 14) u42 42)⟩,⟨⟨(R u72 Z287 72),(R (R Z7464 u16 16) u80 80),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u29 Z1555 29),(R u124 Z3086 124),(R Z5376 u84 84)⟩,⟨⟨Z556,(R (R Z7753 u64 64) u128 128),Z556,Z556⟩,Z1832,Z3641,Z5613⟩,⟨Z988,(R u109 Z2322 109),(R Z4486 u42 42),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7303 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1410,(R Z2786 u126 126),(R (R Z5199 u38 38) u84 84)⟩,⟨⟨(R u72 Z392 72),Z7513,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u93 Z1594 93),(R (R Z3237 u47 47) u61 61),(R (R Z5423 u39 39) u103 103)⟩,⟨⟨Z585,(R (R Z7807 u64 64) u128 128),Z585,Z585⟩,(R Z1971 u110 110),Z3830,(R (R Z5688 u42 42) u48 48)⟩,⟨(R u93 Z1082 93),(R u113 Z2507 113),(R (R (R Z4631 u39 39) u48 48) u103 103),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7401 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u124 Z1443 124),(R (R Z2862 u24 24) u64 64),(R Z5270 u42 42)⟩,⟨⟨Z492,(R (R Z7587 u64 64) u128 128),Z492,Z492⟩,(R u113 (R u65 Z1704 65) 113),Z3412,(R Z5480 u38 38)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z2133,Z4106,(R Z5757 u38 38)⟩,⟨Z1160,(R u49 Z2532 49),(R (R Z4971 u39 39) u103 103),Z6850⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7439 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u93 Z1490 93),(R u124 Z2987 124),(R (R (R Z5332 u39 39) u84 84) u103 103)⟩,⟨⟨Z511,(R (R Z7704 u64 64) u128 128),Z511,Z511⟩,Z1815,Z3575,(R Z5546 u48 48)⟩,⟨Z907,Z2238,(R Z4254 u84 84),(R (R (R Z5817 u39 39) u42 42) u103 103)⟩,⟨(R u29 Z1255 29),(R u49 Z2588 49),(R (R (R Z5065 u14 14) u39 39) u103 103),(R (R Z6942 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7195 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1369,(R u113 Z2720 113),(R (R (R (R Z5157 u14 14) u38 38) u39 39) u103 103)⟩,⟨⟨Z293,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z293,Z293⟩,(R u29 Z1565 29),(R u124 Z3093 124),(R (R (R (R Z5382 u38 38) u39 39) u84 84) u103 103)⟩,⟨⟨Z562,(R (R Z7767 u64 64) u128 128),Z562,Z562⟩,Z1836,Z3719,(R (R (R Z5627 u39 39) u48 48) u103 103)⟩,⟨Z997,(R u109 Z2412 109),(R (R Z4559 u39 39) u103 103),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7354,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1415,Z2818,(R (R Z5214 u39 39) u103 103)⟩,⟨⟨(R u1 Z408 1),Z7524,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1628 u24 24) u64 64),(R (R Z3261 u125 125) u128 128),Z5437⟩,⟨⟨Z600,Z7823,Z600,Z600⟩,(R Z1976 u110 110),Z3866,(R Z5712 u48 48)⟩,⟨Z1114,(R u113 Z2511 113),(R (R Z4647 u39 39) u103 103),(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7407 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u124 Z1455 124),(R u88 Z2870 88),(R (R (R Z5285 u39 39) u42 42) u103 103)⟩,⟨⟨Z498,Z7607,Z498,Z498⟩,(R (R Z1737 u38 38) u42 42),Z3488,(R (R Z5484 u39 39) u103 103)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z2183 u110 110),(R (R (R Z4159 u14 14) u39 39) u103 103),(R (R Z5767 u39 39) u103 103)⟩,⟨(R u88 Z1180 88),(R u113 Z2552 113),Z4992,Z6857⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7445 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1501 29),Z3018,(R (R Z5347 u48 48) u84 84)⟩,⟨⟨Z518,(R (R Z7729 u64 64) u128 128),Z518,Z518⟩,Z1820,Z3585,(R (R (R Z5561 u39 39) u48 48) u103 103)⟩,⟨(R Z931 u84 84),(R u124 Z2271 124),(R Z4274 u84 84),(R (R Z5824 u39 39) u103 103)⟩,⟨(R u93 Z1292 93),(R u113 Z2604 113),(R (R (R Z5083 u14 14) u48 48) u84 84),(R (R Z7000 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7249,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1388,(R u62 Z2743 62),(R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103)⟩,⟨⟨(R u72 Z331 72),(R (R Z7479 u16 16) u80 80),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u29 Z1569 29),(R (R u124 Z3101 124) u128 128),(R (R (R Z5393 u39 39) u84 84) u103 103)⟩,⟨⟨Z567,Z7776,Z567,Z567⟩,Z1854,Z3763,Z5659⟩,⟨Z1004,Z2466,(R (R Z4594 u38 38) u42 42),(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7364,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1421,(R Z2837 u103 103),(R Z5228 u42 42)⟩,⟨⟨(R Z455 u77 77),(R (R Z7538 u64 64) u128 128),(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z3327,Z5460⟩,⟨⟨(R Z616 u80 80),(R (R Z7839 u64 64) u128 128),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u72 Z2069 72),Z3880,(R (R (R Z5727 u39 39) u48 48) u103 103)⟩,⟨(R Z1121 u24 24),(R u113 Z2515 113),Z4718,Z6839⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7415 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1470 29),(R Z2887 u128 128),(R Z5298 u48 48)⟩,⟨⟨Z502,Z7618,Z502,Z502⟩,Z1761,Z3498,Z5498⟩,⟨(R u49 (R u1 Z849 1) 49),Z2189,Z4203,(R (R (R (R Z5789 u38 38) u39 39) u42 42) u103 103)⟩,⟨Z1200,(R u113 Z2556 113),(R (R Z5013 u39 39) u103 103),(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7449 u16 16) u80 80),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u62 (R u29 Z1507 29) 62),(R u124 Z3035 124),(R (R Z5358 u48 48) u84 84)⟩,⟨⟨Z539,Z7735,Z539,Z539⟩,Z1824,Z3614,(R Z5580 u48 48)⟩,⟨Z941,(R u124 Z2280 124),(R (R Z4338 u39 39) u103 103),(R (R Z5838 u42 42) u48 48)⟩,⟨Z1316,(R u113 Z2614 113),(R (R Z5097 u14 14) u48 48),(R (R Z7074 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7266,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1402,Z2772,(R (R Z5178 u14 14) u48 48)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z7490,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R u93 Z1590 93),Z3211,(R (R Z5403 u48 48) u84 84)⟩,⟨⟨Z575,(R (R Z7790 u64 64) u128 128),Z575,Z575⟩,(R u109 Z1905 109),Z3774,(R Z5667 u48 48)⟩,⟨(R u29 Z1044 29),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z4622 u39 39) u42 42) u103 103),Z6793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7391 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1430,Z2841,(R Z5249 u38 38)⟩,⟨⟨Z486,Z7557,Z486,Z486⟩,(R u49 (R u1 Z1669 1) 49),Z3352,(R Z5468 u48 48)⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R u72 Z2076 72),Z3886,Z5739⟩,⟨(R u88 Z1134 88),Z2522,(R (R Z4947 u48 48) u84 84),Z6843⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7434 u16 16) u80 80),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u93 Z1484 93),(R Z2942 u125 125),(R Z5306 u48 48)⟩,⟨⟨Z506,(R (R Z7631 u64 64) u128 128),Z506,Z506⟩,(R Z1791 u39 39),Z3536,(R Z5527 u48 48)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2218,(R (R Z4222 u39 39) u103 103),(R (R Z5796 u38 38) u42 42)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R u49 Z2578 49),(R (R (R Z5031 u39 39) u48 48) u103 103),(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨Z283,(R (R Z7455 u16 16) u80 80),Z283,Z283⟩,(R u93 Z1531 93),Z3043,(R Z5369 u84 84)⟩,⟨⟨Z546,Z7742,Z546,Z546⟩,Z1828,Z3620,Z5604⟩,⟨Z979,(R u124 Z2285 124),(R (R Z4438 u39 39) u103 103),Z6734⟩,⟨Z1341,Z2647,(R (R Z5133 u14 14) u48 48),Z7090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7153,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1359,(R u49 Z2682 49),(R Z5151 u14 14)⟩,⟨⟨(R u72 Z288 72),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u29 Z1556 29),(R u124 Z3087 124),(R (R Z5377 u48 48) u84 84)⟩,⟨⟨Z559,(R (R Z7758 u64 64) u128 128),Z559,Z559⟩,Z1833,Z3642,(R (R (R Z5617 u38 38) u39 39) u103 103)⟩,⟨Z991,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4498,(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1411,Z2787,(R (R (R Z5200 u39 39) u84 84) u103 103)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z7516,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R u93 Z1595 93),(R (R Z3258 u125 125) u128 128),(R Z5424 u42 42)⟩,⟨⟨(R Z590 u16 16),(R (R Z7811 u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1972 u110 110),Z3854,(R Z5689 u42 42)⟩,⟨Z1091,(R u113 Z2508 113),(R (R (R Z4632 u39 39) u48 48) u103 103),Z6807⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7403 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u124 Z1446 124),(R (R Z2864 u24 24) u64 64),Z5271⟩,⟨⟨Z495,(R (R Z7596 u64 64) u128 128),Z495,Z495⟩,(R u113 (R u65 Z1705 65) 113),Z3434,(R (R (R Z5481 u39 39) u42 42) u103 103)⟩,⟨Z767,Z2166,(R Z4123 u14 14),(R Z5760 u38 38)⟩,⟨Z1167,(R u113 Z2549 113),(R Z4974 u48 48),Z6851⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7440 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1493 93),(R u124 Z2988 124),(R (R Z5333 u42 42) u84 84)⟩,⟨⟨Z512,(R (R Z7711 u64 64) u128 128),Z512,Z512⟩,(R Z1817 u103 103),Z3578,(R (R (R Z5551 u38 38) u39 39) u103 103)⟩,⟨Z908,Z2242,(R Z4262 u84 84),(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103)⟩,⟨(R u29 Z1261 29),(R u49 Z2591 49),(R (R Z5068 u14 14) u48 48),(R (R Z6958 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7196 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1381,(R Z2731 u125 125),(R (R Z5161 u14 14) u38 38)⟩,⟨⟨Z300,(R (R Z7474 u16 16) u80 80),Z300,Z300⟩,(R u29 Z1566 29),(R u124 Z3098 124),(R (R (R Z5383 u38 38) u42 42) u84 84)⟩,⟨⟨Z563,Z7769,Z563,Z563⟩,Z1837,Z3722,(R Z5634 u42 42)⟩,⟨Z998,(R u109 Z2420 109),(R (R Z4560 u39 39) u103 103),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7356,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1416,(R Z2834 u103 103),Z5216⟩,⟨⟨(R u65 Z434 65),(R (R Z7530 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1629 u16 16) u64 64),(R Z3263 u125 125),Z5444⟩,⟨⟨Z605,(R (R Z7826 u64 64) u128 128),Z605,Z605⟩,Z2030,Z3868,Z5713⟩,⟨(R Z1116 u24 24),(R u113 Z2512 113),(R Z4650 u42 42),Z6833⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u124 Z1458 124),Z2872,(R (R (R Z5287 u39 39) u48 48) u103 103)⟩,⟨⟨Z499,(R (R Z7611 u64 64) u128 128),Z499,Z499⟩,Z1749,Z3489,(R (R Z5489 u42 42) u48 48)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z2184 u110 110),(R (R Z4163 u14 14) u42 42),(R Z5770 u42 42)⟩,⟨(R u88 Z1181 88),(R u113 Z2553 113),(R Z4997 u48 48),(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z7446 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1502 29),(R Z3023 u60 60),(R Z5348 u84 84)⟩,⟨⟨Z519,(R (R Z7731 u64 64) u128 128),Z519,Z519⟩,Z1821,Z3589,(R (R Z5567 u42 42) u48 48)⟩,⟨(R Z932 u84 84),(R u124 Z2274 124),(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z5827 u39 39) u103 103)⟩,⟨Z1304,(R u113 Z2605 113),(R (R Z5084 u14 14) u84 84),Z7009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7251,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1391,(R u62 Z2749 62),(R (R (R Z5168 u14 14) u39 39) u103 103)⟩,⟨⟨(R u72 Z332 72),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u93 Z1580 93),(R (R u124 Z3104 124) u128 128),(R (R (R Z5396 u39 39) u84 84) u103 103)⟩,⟨⟨Z568,Z7777,Z568,Z568⟩,Z1859,Z3765,(R (R Z5664 u39 39) u103 103)⟩,⟨Z1005,(R (R Z2482 u110 110) u128 128),(R Z4599 u38 38),(R (R Z6788 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7371,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1424,(R Z2838 u103 103),(R Z5230 u48 48)⟩,⟨⟨Z459,Z7546,Z459,Z459⟩,(R u88 Z1637 88),Z3333,(R Z5464 u38 38)⟩,⟨⟨(R Z617 u80 80),(R (R Z7845 u64 64) u128 128),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u72 Z2071 72),Z3881,(R (R Z5728 u39 39) u103 103)⟩,⟨(R u88 Z1122 88),(R u113 Z2517 113),(R Z4911 u14 14),Z6840⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7417 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1474 29),(R u49 Z2895 49),Z5299⟩,⟨⟨Z503,Z7623,Z503,Z503⟩,Z1762,Z3512,(R Z5499 u48 48)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2198,Z4207,(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R u113 Z2557 113),(R Z5014 u42 42),Z6869⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u72 Z275 72),(R u72 Z275 72)⟩,(R u62 (R u29 Z1509 29) 62),Z3037,(R Z5359 u84 84)⟩,⟨⟨Z541,Z7736,Z541,Z541⟩,Z1825,Z3615,Z5588⟩,⟨Z943,Z2281,(R (R Z4340 u39 39) u103 103),(R (R Z5843 u42 42) u48 48)⟩,⟨Z1322,(R u113 Z2615 113),(R (R Z5110 u14 14) u48 48),(R (R Z7077 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7289 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1406,Z2779,(R (R Z5183 u14 14) u48 48)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z7495,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u93 Z1591 93),(R (R Z3233 u61 61) u64 64),(R Z5404 u84 84)⟩,⟨⟨Z579,(R (R Z7795 u64 64) u128 128),Z579,Z579⟩,(R u109 Z1906 109),Z3823,Z5671⟩,⟨(R u29 Z1050 29),(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z4623 u39 39) u42 42) u103 103),Z6795⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7394 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1437 u60 60),Z2843,(R Z5253 u48 48)⟩,⟨⟨Z488,(R (R Z7560 u64 64) u128 128),Z488,Z488⟩,(R u49 (R u1 Z1675 1) 49),Z3359,(R (R (R Z5473 u38 38) u39 39) u103 103)⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R u109 Z2110 109),Z4055,(R Z5743 u48 48)⟩,⟨Z1140,(R u49 Z2525 49),(R Z4948 u84 84),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z7435 u16 16) u80 80),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u93 Z1485 93),Z2946,(R (R Z5318 u38 38) u84 84)⟩,⟨⟨Z507,Z7694,Z507,Z507⟩,(R Z1812 u103 103),Z3540,(R (R Z5534 u39 39) u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2220,(R (R Z4223 u39 39) u103 103),(R (R Z5798 u38 38) u42 42)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R u49 Z2579 49),(R Z5042 u48 48),(R (R Z6880 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z7456 u16 16) u80 80),(R u72 Z284 72),(R u72 Z284 72)⟩,(R u93 Z1532 93),Z3044,(R (R Z5373 u38 38) u84 84)⟩,⟨⟨Z550,(R (R Z7747 u64 64) u128 128),Z550,Z550⟩,Z1829,Z3632,(R (R Z5609 u39 39) u103 103)⟩,⟨(R Z984 u84 84),(R u124 Z2287 124),(R (R Z4439 u39 39) u103 103),Z6737⟩,⟨Z1354,(R u124 Z2659 124),(R (R (R Z5140 u14 14) u39 39) u103 103),(R (R Z7094 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7166 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1360,(R u113 Z2708 113),(R (R Z5152 u14 14) u48 48)⟩,⟨⟨(R u72 Z289 72),(R (R Z7468 u16 16) u80 80),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u29 Z1557 29),(R u124 Z3088 124),(R Z5378 u84 84)⟩,⟨⟨Z560,(R (R Z7762 u64 64) u128 128),Z560,Z560⟩,Z1834,Z3689,(R Z5621 u38 38)⟩,⟨Z992,(R u109 Z2409 109),(R (R Z4522 u39 39) u103 103),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7319 u64 64) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1413,Z2792,(R (R Z5203 u48 48) u84 84)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z7521 u64 64) u128 128),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,Z1606,(R (R Z3259 u125 125) u128 128),(R Z5426 u48 48)⟩,⟨⟨Z593,(R (R Z7814 u64 64) u128 128),Z593,Z593⟩,(R Z1974 u110 110),Z3855,(R Z5693 u48 48)⟩,⟨Z1095,(R u113 Z2509 113),(R (R Z4634 u39 39) u103 103),Z6812⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7405 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u124 Z1449 124),(R (R Z2865 u24 24) u64 64),(R Z5281 u38 38)⟩,⟨⟨Z496,(R (R Z7604 u64 64) u128 128),Z496,Z496⟩,(R Z1735 u38 38),Z3460,(R (R Z5482 u39 39) u103 103)⟩,⟨(R (R Z771 u77 77) u80 80),Z2177,(R (R Z4155 u14 14) u38 38),(R (R (R Z5763 u39 39) u48 48) u103 103)⟩,⟨(R Z1170 u24 24),(R u113 Z2550 113),(R Z4986 u48 48),(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z2997 u126 126),(R Z5342 u84 84)⟩,⟨⟨Z513,(R (R Z7717 u64 64) u128 128),Z513,Z513⟩,Z1818,Z3579,(R (R (R Z5559 u39 39) u42 42) u103 103)⟩,⟨Z927,Z2251,(R Z4266 u84 84),(R (R (R Z5822 u39 39) u42 42) u103 103)⟩,⟨(R u93 Z1281 93),(R u113 Z2602 113),(R (R Z5075 u14 14) u84 84),(R (R Z6970 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7197 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1383,Z2734,(R (R (R (R Z5165 u14 14) u39 39) u42 42) u103 103)⟩,⟨⟨(R u72 Z328 72),(R (R Z7475 u16 16) u80 80),(R u72 Z328 72),(R u72 Z328 72)⟩,(R u29 Z1567 29),(R (R u124 Z3099 124) u128 128),(R (R (R (R Z5390 u39 39) u42 42) u84 84) u103 103)⟩,⟨⟨Z564,Z7770,Z564,Z564⟩,Z1838,Z3724,(R Z5643 u48 48)⟩,⟨Z999,(R u109 Z2421 109),(R (R (R Z4590 u38 38) u39 39) u103 103),(R (R Z6785 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7361 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1418,Z2835,(R Z5217 u48 48)⟩,⟨⟨(R u65 Z441 65),Z7532,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z3317,(R Z5449 u48 48)⟩,⟨⟨Z611,(R (R Z7831 u64 64) u128 128),Z611,Z611⟩,(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48),Z3874,(R (R (R Z5725 u39 39) u42 42) u103 103)⟩,⟨(R Z1117 u24 24),(R u113 Z2513 113),(R Z4670 u42 42),Z6836⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7412 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1460 u84 84),(R u88 Z2873 88),(R (R Z5288 u39 39) u103 103)⟩,⟨⟨Z500,Z7613,Z500,Z500⟩,Z1759,Z3493,(R Z5494 u48 48)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2185 u110 110),(R (R Z4169 u14 14) u48 48),(R Z5773 u42 42)⟩,⟨Z1190,(R u113 Z2554 113),Z4998,Z6863⟩⟩,⟨⟨⟨Z247,(R (R Z7447 u16 16) u80 80),Z247,Z247⟩,(R u62 (R u29 Z1504 29) 62),(R u124 Z3031 124),(R Z5353 u84 84)⟩,⟨⟨Z522,Z7733,Z522,Z522⟩,Z1822,Z3591,(R Z5568 u42 42)⟩,⟨(R Z933 u84 84),Z2275,Z4322,(R (R (R Z5828 u39 39) u48 48) u103 103)⟩,⟨Z1307,(R u113 Z2612 113),(R (R Z5093 u14 14) u38 38),(R (R Z7021 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7257,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1395,(R u62 Z2752 62),(R (R (R Z5173 u14 14) u42 42) u48 48)⟩,⟨⟨(R u72 Z334 72),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u93 Z1582 93),(R u62 (R u46 Z3175 46) 62),(R (R (R Z5398 u42 42) u48 48) u84 84)⟩,⟨⟨Z573,(R (R Z7781 u64 64) u128 128),Z573,Z573⟩,Z1867,Z3769,(R Z5665 u42 42)⟩,⟨Z1009,(R (R Z2483 u80 80) u110 110),(R Z4606 u38 38),(R (R Z6789 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7382 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1425,(R Z2839 u103 103),Z5234⟩,⟨⟨Z473,(R (R Z7551 u64 64) u128 128),Z473,Z473⟩,(R u88 Z1643 88),Z3335,(R (R Z5465 u39 39) u103 103)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7847 u64 64) u128 128),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u72 Z2072 72),Z3883,(R (R Z5731 u39 39) u103 103)⟩,⟨(R u88 Z1132 88),(R u113 Z2519 113),(R (R (R Z4913 u14 14) u39 39) u103 103),Z6841⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7418 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1477 29),(R u113 Z2933 113),Z5302⟩,⟨⟨Z504,(R (R Z7626 u64 64) u128 128),Z504,Z504⟩,Z1763,Z3528,(R (R Z5513 u39 39) u103 103)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2211 u41 41) u47 47),Z4215,(R (R (R Z5792 u38 38) u39 39) u103 103)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R u113 Z2558 113),Z5017,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z7453 u16 16) u80 80),(R u72 Z276 72),(R u72 Z276 72)⟩,(R u93 Z1527 93),Z3038,(R (R (R Z5365 u39 39) u84 84) u103 103)⟩,⟨⟨Z543,(R (R Z7740 u64 64) u128 128),Z543,Z543⟩,Z1826,Z3617,(R Z5593 u48 48)⟩,⟨Z945,(R u124 Z2282 124),(R (R Z4390 u39 39) u103 103),(R Z5853 u48 48)⟩,⟨Z1328,(R u113 Z2616 113),(R Z5123 u14 14),Z7084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7301 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1407,(R Z2782 u126 126),(R (R Z5186 u14 14) u48 48)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z7496,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R u93 Z1592 93),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5408 u48 48) u84 84)⟩,⟨⟨Z580,Z7797,Z580,Z580⟩,(R Z1920 u103 103),Z3826,(R (R (R Z5672 u38 38) u39 39) u103 103)⟩,⟨(R u29 Z1051 29),(R u49 Z2505 49),(R (R Z4627 u39 39) u103 103),Z6800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7398 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1439 u60 60),Z2846,(R (R Z5260 u39 39) u103 103)⟩,⟨⟨Z489,(R (R Z7563 u64 64) u128 128),Z489,Z489⟩,(R u113 (R u65 Z1695 65) 113),Z3372,(R Z5475 u38 38)⟩,⟨(R (R Z745 u13 13) u16 16),(R u109 Z2116 109),(R (R Z4090 u39 39) u103 103),(R (R (R Z5753 u38 38) u39 39) u103 103)⟩,⟨Z1146,(R u49 Z2530 49),(R Z4961 u48 48),Z6848⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z7437 u16 16) u80 80),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u93 Z1486 93),(R u62 Z2953 62),(R (R (R Z5319 u39 39) u84 84) u103 103)⟩,⟨⟨Z508,(R (R Z7696 u64 64) u128 128),Z508,Z508⟩,(R Z1813 u103 103),Z3564,Z5541⟩,⟨Z894,Z2224,(R Z4226 u42 42),(R (R Z5807 u38 38) u48 48)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R u49 Z2586 49),(R Z5047 u48 48),(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u93 Z1534 93),Z3051,(R (R (R Z5374 u39 39) u84 84) u103 103)⟩,⟨⟨Z551,Z7748,Z551,Z551⟩,Z1830,Z3635,Z5611⟩,⟨(R Z985 u84 84),(R u109 Z2318 109),(R (R Z4482 u39 39) u103 103),Z6742⟩,⟨Z1355,(R u124 Z2665 124),(R (R Z5148 u14 14) u38 38),Z7122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7191 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1368,(R u113 Z2719 113),(R Z5153 u14 14)⟩,⟨⟨Z291,(R (R Z7469 u16 16) u80 80),Z291,Z291⟩,(R u29 Z1564 29),(R u124 Z3092 124),(R Z5381 u84 84)⟩,⟨⟨Z561,(R (R Z7765 u64 64) u128 128),Z561,Z561⟩,Z1835,Z3691,(R (R Z5626 u39 39) u103 103)⟩,⟨Z993,(R u109 Z2411 109),(R (R Z4523 u39 39) u103 103),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7353,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1414,Z2796,(R Z5213 u38 38)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z7522,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R (R Z1627 u16 16) u24 24),(R (R Z3260 u125 125) u128 128),(R Z5434 u38 38)⟩,⟨⟨Z599,(R (R Z7816 u64 64) u128 128),Z599,Z599⟩,(R Z1975 u110 110),Z3861,(R (R Z5709 u39 39) u103 103)⟩,⟨Z1102,(R u113 Z2510 113),(R (R Z4646 u39 39) u103 103),Z6813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7406 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u124 Z1452 124),(R (R Z2866 u24 24) u64 64),(R Z5284 u38 38)⟩,⟨⟨Z497,Z7606,Z497,Z497⟩,(R Z1736 u42 42),Z3463,(R (R (R Z5483 u39 39) u48 48) u103 103)⟩,⟨(R (R Z772 u77 77) u80 80),Z2182,(R (R (R Z4158 u14 14) u39 39) u103 103),(R (R Z5764 u39 39) u103 103)⟩,⟨(R Z1172 u24 24),(R u113 Z2551 113),Z4987,Z6856⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7444 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1500,Z2999,(R Z5346 u84 84)⟩,⟨⟨Z517,(R (R Z7726 u64 64) u128 128),Z517,Z517⟩,Z1819,Z3582,(R (R Z5560 u39 39) u103 103)⟩,⟨(R Z930 u84 84),Z2269,(R Z4270 u84 84),(R (R (R Z5823 u39 39) u48 48) u103 103)⟩,⟨(R u93 Z1286 93),(R u113 Z2603 113),(R (R (R Z5081 u14 14) u42 42) u84 84),Z6994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7248,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1386,(R u62 Z2736 62),(R (R (R Z5166 u14 14) u39 39) u103 103)⟩,⟨⟨(R u72 Z329 72),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u72 Z329 72),(R u72 Z329 72)⟩,(R u29 Z1568 29),(R (R u124 Z3100 124) u128 128),(R (R (R (R Z5392 u39 39) u48 48) u84 84) u103 103)⟩,⟨⟨Z565,(R (R Z7775 u64 64) u128 128),Z565,Z565⟩,Z1850,Z3756,(R Z5658 u48 48)⟩,⟨Z1003,(R u109 Z2424 109),(R (R (R Z4591 u38 38) u39 39) u103 103),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7362,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1419,(R Z2836 u103 103),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u65 Z446 65),Z7533,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z3318,(R Z5455 u38 38)⟩,⟨⟨(R Z613 u80 80),(R (R Z7836 u64 64) u128 128),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R (R Z2055 u8 8) u39 39) u48 48),Z3875,(R (R Z5726 u39 39) u103 103)⟩,⟨(R Z1118 u24 24),(R u113 Z2514 113),Z4678,(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7413 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1468 29),(R u88 Z2879 88),(R (R Z5291 u39 39) u103 103)⟩,⟨⟨Z501,(R (R Z7617 u64 64) u128 128),Z501,Z501⟩,Z1760,Z3495,Z5495⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2188 u110 110),(R Z4186 u14 14),Z5778⟩,⟨Z1193,(R u113 Z2555 113),Z5008,Z6864⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z7448 u16 16) u80 80),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,(R u29 Z1505 29),(R u124 Z3032 124),(R (R (R Z5355 u39 39) u84 84) u103 103)⟩,⟨⟨Z531,Z7734,Z531,Z531⟩,Z1823,Z3613,(R Z5572 u48 48)⟩,⟨Z934,Z2279,(R Z4334 u38 38),(R (R (R Z5831 u39 39) u48 48) u103 103)⟩,⟨Z1309,(R u113 Z2613 113),(R (R (R Z5094 u14 14) u39 39) u103 103),(R (R Z7033 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7259,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1396,Z2763,(R (R Z5174 u14 14) u42 42)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1583 93),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5399 u42 42) u84 84)⟩,⟨⟨Z574,(R (R Z7786 u64 64) u128 128),Z574,Z574⟩,Z1869,Z3771,Z5666⟩,⟨(R Z1011 u24 24),(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z4618 u38 38),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7387 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1427,Z2840,Z5248⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z7552,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R (R Z1655 u80 80) u128 128),Z3339,Z5467⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),(R u72 Z2074 72),Z3884,(R Z5734 u42 42)⟩,⟨(R u88 Z1133 88),(R u113 Z2521 113),(R Z4942 u84 84),Z6842⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z161,Z161⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2934 113),(R Z5303 u48 48)⟩,⟨⟨Z505,(R (R Z7629 u64 64) u128 128),Z505,Z505⟩,(R Z1788 u39 39),Z3531,(R Z5516 u48 48)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2217,(R Z4219 u38 38),(R (R (R Z5795 u38 38) u39 39) u103 103)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R u49 Z2576 49),(R (R (R Z5021 u38 38) u39 39) u103 103),Z6874⟩⟩,⟨⟨⟨Z282,(R (R Z7454 u16 16) u80 80),Z282,Z282⟩,(R u93 Z1529 93),Z3042,(R (R Z5368 u48 48) u84 84)⟩,⟨⟨Z544,Z7741,Z544,Z544⟩,Z1827,Z3619,(R Z5603 u48 48)⟩,⟨Z962,(R u124 Z2284 124),(R (R Z4392 u39 39) u103 103),Z5859⟩,⟨Z1329,(R u113 Z2617 113),(R Z5128 u14 14),Z7089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7302 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1409,(R Z2784 u126 126),(R Z5196 u84 84)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z7500 u64 64) u128 128),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u93 Z1593 93),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5422 u38 38)⟩,⟨⟨Z581,Z7803,Z581,Z581⟩,Z1954,Z3829,(R (R (R Z5682 u39 39) u48 48) u103 103)⟩,⟨(R u93 Z1076 93),(R u113 Z2506 113),(R (R (R Z4630 u39 39) u48 48) u103 103),Z6801⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7400 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1442,Z2852,(R (R Z5269 u39 39) u103 103)⟩,⟨⟨Z491,Z7582,Z491,Z491⟩,(R u113 (R u65 Z1701 65) 113),Z3375,(R (R Z5476 u38 38) u48 48)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R u109 Z2122 109),(R (R Z4091 u39 39) u103 103),(R Z5755 u38 38)⟩,⟨Z1148,(R u49 Z2531 49),Z4962,Z6849⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z7438 u16 16) u80 80),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u93 Z1489 93),(R u62 Z2964 62),(R (R Z5322 u48 48) u84 84)⟩,⟨⟨Z509,Z7702,Z509,Z509⟩,(R Z1814 u103 103),Z3572,(R (R Z5543 u39 39) u103 103)⟩,⟨Z906,Z2235,(R Z4227 u42 42),(R Z5813 u38 38)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R u49 Z2587 49),(R (R Z5057 u14 14) u84 84),(R (R Z6938 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z7462 u16 16) u80 80),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u29 Z1554 29),(R u124 Z3080 124),(R (R Z5375 u42 42) u84 84)⟩,⟨⟨Z555,Z7749,Z555,Z555⟩,Z1831,Z3639,(R Z5612 u48 48)⟩,⟨(R Z986 u84 84),(R u109 Z2319 109),(R (R Z4483 u39 39) u103 103),Z6743⟩,⟨Z1356,(R u124 Z2668 124),(R (R (R Z5149 u14 14) u39 39) u103 103),(R (R Z7127 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12998 ok12998)
