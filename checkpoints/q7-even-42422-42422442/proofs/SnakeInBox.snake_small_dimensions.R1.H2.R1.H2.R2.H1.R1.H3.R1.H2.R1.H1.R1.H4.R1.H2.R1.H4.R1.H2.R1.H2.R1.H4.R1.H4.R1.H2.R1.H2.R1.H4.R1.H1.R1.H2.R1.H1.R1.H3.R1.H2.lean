import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s33725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 9076734911060837531662) (lf 57349)) (node (lf 1515685) (lf 136349911375900) (lf 1515685) (lf 1515685)) (node (lf 13423386756) (lf 12214501430) (lf 13423386756) (lf 13423386756)) (node (lf 16577798375) (lf 8855446079352376918102) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188989885118226436) (lf 3309863) (lf 8707800052675719594040) (lf 1188989885118226436)) (node (lf 16174669997) (lf 1008906383028650038) (lf 16174669997) (lf 16174669997)) (node (lf 1958091) (lf 85767544733724) (lf 1958091) (lf 1958091)) (node (lf 62129856929839) (lf 1130511268542185492) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1144046255204073539) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977352) (lf 7084360467899201519662) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 64328208916533) (lf 972885277557686299) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12819095703) (lf 105564055535632) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1117002670965063734) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1153035863748902932) (lf 1204363)) (node (lf 11745468587) (lf 1080953531370700830) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 13422461000) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1130484879457419272) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740957921293) (lf 3424567) (lf 1153049061109858372) (lf 24740957921293)) (node (lf 16308920467) (lf 1144019869408149568) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 8264961087021922041886) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 1130531059885998102) (lf 17114718443) (lf 17114718443))) (node (node (lf 98966046916740) (lf 3195245) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 15033171984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 7896107279136445759534) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 140751448268880) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 10469531676) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 109961766567966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827459) (lf 9371846814931498893376) (lf 827459) (lf 827459)) (node (lf 14020088513050675347548) (lf 1153040261258608652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 11611234445) (lf 1080958476085649452) (lf 11611234445) (lf 11611234445)) (node (lf 14564270217) (lf 16107044948) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 1130485979237498892) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3522881) (lf 9076861061328427384936) (lf 1171471)) (node (lf 101716973740181) (lf 138549404860492) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 8855446048566051340318) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 1130533259848810532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 819742003734659206) (lf 3162487) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 864786790262095888) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956932425629850) (lf 1135043457217167406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 1108015258624950299) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12148121765) (lf 13422362691) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 9298239982621621616704) (lf 1990819) (lf 1990819)) (node (lf 69826975227967) (lf 8781325797102559870990) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 1153051257985663012) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 1135002774548742190) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 16913465468) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130504671069667342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9346855575561) (lf 3424597) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1080981565829988419) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1116992774689177644) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 1130538757541249062) (lf 1990771) (lf 1990771))) (node (node (lf 10478164980977407000588) (lf 3383707) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 136352864206864) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 8265105214304626065460) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554745) (lf 1153012773199069192) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10847144912192639614982) (lf 16912769148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17248559293) (lf 138550143057966) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 9372081006510169096264) (lf 15638241445) (lf 15638241445)) (node (lf 141304358969569) (lf 8707610878401625505806) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8781695092272004923406) (lf 155655)) (node (lf 1515657) (lf 1144000075715338268) (lf 1515657) (lf 1515657)) (node (lf 1761481) (lf 138550679928886) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 9298240000213807661152) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 3375405) (lf 8781623057767711047736) (lf 1006739467)) (node (lf 1581229) (lf 1144014371850010678) (lf 1581229) (lf 1581229)) (node (lf 1958031) (lf 1008892084881096732) (lf 1958031) (lf 1958031)) (node (lf 69826438324271) (lf 1071941933398343700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465171) (lf 3490145) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 1144052852273938499) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 7379517380278345973806) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641320629) (lf 1130533261996294212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8191210140077751713934) (lf 5100822544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 10469605404) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 1080963973643862070) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9187586568371679461560) (lf 8781316788803793485836) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3211529) (lf 7674593214670058078230) (lf 1089541)) (node (lf 15772016811) (lf 1144003926154002462) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 16644636744) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712081641) (lf 1130504670667014152) (lf 16712081641) (lf 16712081641))) (node (node (lf 42334217805837) (lf 3309881) (lf 8781623070961850581072) (lf 42334217805837)) (node (lf 31339638579221) (lf 136352864952392) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 86867056361502) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 140747891458070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 3244399) (lf 30238650327059) (lf 30238650327059)) (node (lf 171527639580724) (lf 17046683664) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827037) (lf 1080959575597350958) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 1130534362850115672) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1351843) (lf 11543273516) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 136352327368768) (lf 843811) (lf 843811)) (node (lf 114852565098911132447113276) (lf 6124985643284297842702) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 1153022670682914852) (lf 11074117765)) (node (lf 12684992653) (lf 1144008874291871788) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 123159664394326) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712141) (lf 936833944040112140) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 25840603750411) (lf 3293509) (lf 1153056760375722092) (lf 25840603750411)) (node (lf 134702322573461) (lf 117653516222531) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 8264925065921484406828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 140748495478820) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386419851398) (lf 3342711) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499739) (lf 1144009971319816208) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 8265006135112823734324) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 140753326931995) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15369412773) (lf 1335380) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 138550008840236) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1008916274136842312) (lf 7852597349) (lf 7852597349)) (node (lf 115457101795695841518534718) (lf 7231862345302922264590) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 1153022670817132582) (lf 10134610055)) (node (lf 11745452175) (lf 98966985932852) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 7895981168451274506268) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1044920335231418382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1224988445433233416) (lf 3408215) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796951) (lf 1144031961552699459) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577716439) (lf 9298059827641410191404) (lf 16577716439) (lf 16577716439)) (node (lf 16443662547) (lf 1130517868027969592) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312397) (lf 123156241842243) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 131948912148496) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 9371954894725486215220) (lf 6376054815) (lf 6376054815)) (node (lf 136905775456473) (lf 9002947931467330224136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282290311) (lf 734173611149213724) (lf 12282290311) (lf 12282290311)) (node (lf 2105537) (lf 109963242962996) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 139646433132620) (lf 16443547845) (lf 16443547845)) (node (lf 141304358772929) (lf 7231952417295469838350) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 1153051256509267982) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 864780749256523806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1892567) (lf 12885590080) (lf 1892567) (lf 1892567)) (node (lf 1892519) (lf 137997836312584) (lf 1892519) (lf 1892519))) (node (node (lf 13624254603) (lf 3522861) (lf 9076861034940148318264) (lf 13624254603)) (node (lf 131954281660588) (lf 963875884313002048) (lf 131954281660588) (lf 131954281660588)) (node (lf 62127843418185) (lf 1135043456009207836) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 738675561106538518) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801122309) (lf 3228003) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 11677319184) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007638) (lf 1116992774823395374) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641205941) (lf 140750642700356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15101075613) (lf 123156241842192) (lf 15101075613) (lf 15101075613)) (node (lf 12953559197) (lf 131951865233436) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 9298167919530025418806) (lf 15101305041) (lf 15101305041)) (node (lf 1024123) (lf 8707691942095406694412) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 1153029266813255702) (lf 4630585349)) (node (lf 59926403964965) (lf 819749701120606252) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399365) (lf 14362001484) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 1130522262853320712) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 1153049061915164752) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 10939433036) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1144001175227039774) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 3408241) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 1144000075715018768) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1117010367009701934) (lf 1810587) (lf 1810587)) (node (lf 13798700558169410289718) (lf 140751984877656) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 139648580960286) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1080969471202066496) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 1153002877996924942) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221798021) (lf 3293463) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 139652339056726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722662989) (lf 140747891376140) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9961448981879698046982) (lf 3375437) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 131948912214083) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 810742496027377708) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347177) (lf 1130511269750145062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221203) (lf 3375485) (lf 221203) (lf 221203)) (node (lf 1007679) (lf 105558217064464) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 1117002670830846004) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363702) (lf 140754334629998) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229436549) (lf 15033172003) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 105564793733166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1144024264971223112) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 8781388847497343172622) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1237127) (lf 3227941) (lf 1153035864956862502) (lf 1237127)) (node (lf 16040452263) (lf 136351522775092) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 7895990175650529263644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 140754333843470) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3277145) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1135030262339436640) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 136350985191468) (lf 1777753) (lf 1777753)) (node (lf 16309182643) (lf 1130534360702631992) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832345229) (lf 85766403489808) (lf 14832345229) (lf 14832345229)) (node (lf 2056363) (lf 16643686416) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1144050656874577972) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283609) (lf 1153040260990173192) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8486322024707295297670) (lf 864780749122306076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1080987063388209228) (lf 1892455) (lf 1892455)) (node (lf 141304224686305) (lf 7674728318260832927758) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7674674278363839266836) (lf 1335429)) (node (lf 7181017131) (lf 86866519416862) (lf 7181017131) (lf 7181017131)) (node (lf 126458200129670) (lf 16644571200) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282160193960349040712) (lf 698134917183275016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944059559947) (lf 3506479) (lf 1153056756886061112) (lf 15944059559947)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 7895990176750040891422) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 1130504671606538262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626117) (lf 3211625) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 13422362640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 864786791604420654) (lf 761931) (lf 761931)) (node (lf 1135043461982863540) (lf 1130533262801600592) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 123158188507292) (lf 138546787147792) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091061) (lf 94568603549726) (lf 16980091061) (lf 16980091061)) (node (lf 17248821457) (lf 9372080996614564446262) (lf 17248821457) (lf 17248821457)) (node (lf 2056435) (lf 8707800028486463782924) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 9002947939163911618582) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 963864889196724268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564335817) (lf 16912449612) (lf 14564335817) (lf 14564335817)) (node (lf 16040960235) (lf 1130537656016338952) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 3408193) (lf 1153055658985029712) (lf 85771370446980)) (node (lf 93089501971846011145191444) (lf 123151745384515) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 133055269986450) (lf 8855401012569777553438) (lf 133055269986450) (lf 133055269986450)) (node (lf 62129722695761) (lf 936838892849070116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 3195253) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 1080958476085461008) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1117015864567922734) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 1130537662458789992) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773348927599370608674) (lf 12885426211) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 105564659515436) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 9371909865326282195008) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345000124) (lf 7231799294908138962958) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 9076734923155465437220) (lf 1543577607)) (node (lf 34637770711055) (lf 963865983540813870) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 139653010145376) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 738675560569667598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3490125) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 139648916504660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384979) (lf 1116991675177533484) (lf 14564384979) (lf 14564384979)) (node (lf 17248952553) (lf 1130531060959739942) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1135012667535654928) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1080962874132234292) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 1153003977105915912) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540203047) (lf 16107462768) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028280) (lf 117659421818926) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 9298239987019668127816) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002353) (lf 7231871352502177021966) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1188959098322862084) (lf 3162407) (lf 1153055656166457382) (lf 1188959098322862084)) (node (lf 131403384938639) (lf 864791194952532022) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827025) (lf 7379517370382741323804) (lf 1827025) (lf 1827025)) (node (lf 1135037413930598572) (lf 747682760227078164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 136355548889155) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1117015864433705004) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415221) (lf 1130538758749208632) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551816850382935736334) (lf 94562496643088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 1135039055815114768) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 900819986133090358) (lf 14967038111) (lf 14967038111)) (node (lf 136905641107641) (lf 1153055654153191432) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1908903) (lf 85767544659996) (lf 1908903) (lf 1908903)) (node (lf 97926681079912863791333380) (lf 139650057355316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 136353803845716) (lf 7986864231) (lf 7986864231)) (node (lf 141303956250817) (lf 1153029266276384782) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155653) (lf 9482770506746634698944) (lf 1153035863346249742) (lf 155653)) (node (lf 1351817) (lf 1134996726765027356) (lf 1351817) (lf 1351817)) (node (lf 125357748953220) (lf 123157516910646) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908967) (lf 9371954913417183887446) (lf 1908967) (lf 1908967))) (node (node (lf 13490004101) (lf 3326247) (lf 8781587028970692018232) (lf 13490004101)) (node (lf 1581231) (lf 1080963977066709046) (lf 1581231) (lf 1581231)) (node (lf 1663119) (lf 963856087936237596) (lf 1663119) (lf 1663119)) (node (lf 69826572574823) (lf 1130522263658627092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 138555109113923) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346960968) (lf 8264952088618760306734) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13724936101522781798452) (lf 972885279906660420) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14966579351) (lf 105557613084688) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 100066027552796) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 9298059833138968330294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360920) (lf 7674512144379207122956) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1153040261795479572) (lf 1335435)) (node (lf 11611234443) (lf 1080950779504255006) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 1130485978969063432) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3178809) (lf 9076861041537218084932) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 109956800512067) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 8265006123018195828766) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485231) (lf 1130534358420930582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733704834072708) (lf 3244397) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 16107044880) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 9371846805035894243374) (lf 778267) (lf 778267)) (node (lf 69826975260759) (lf 140754334384208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 10603823134) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 105558754033728) (lf 827427) (lf 827427)) (node (lf 14020088513050675347516) (lf 9076861010750892507148) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 15906218155) (lf 136350985904172) (lf 15906218155) (lf 15906218155)) (node (lf 15638012041) (lf 2031700) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 1130493675819008012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204107) (lf 3547567) (lf 1153051262549065832) (lf 17043571204107)) (node (lf 134702591025331) (lf 138546787221571) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 1117015863494180894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1130534359360454692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 3211639) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 95662612267024) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 9372080992216517935150) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 1108015261108060268) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11611185285) (lf 622627) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 123156845821996) (lf 12819292319) (lf 12819292319)) (node (lf 1089999768121016482) (lf 1135043458425126976) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 14093884496544902529086) (lf 1153003977508569102) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 7674674288259443916838) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 1144009973803499566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 17047683198) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 1130511268139532302) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898509) (lf 3473749) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 136353803845699) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 9297978762848117375020) (lf 16577650899) (lf 16577650899)) (node (lf 7986913395) (lf 140748629696550) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606868) (lf 3408255) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 1135017065582231568) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 8855446060660679245876) (lf 8523620447) (lf 8523620447)) (node (lf 141303956300009) (lf 1153022668803866632) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282355879) (lf 16912449603) (lf 12282355879) (lf 12282355879)) (node (lf 1581241) (lf 139649654702126) (lf 1581241) (lf 1581241)) (node (lf 16443613413) (lf 123151745450060) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969537) (lf 8781397854696597929998) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 9076842997451894620174) (lf 286727)) (node (lf 1908921) (lf 774708756708950046) (lf 1908921) (lf 1908921)) (node (lf 1892553) (lf 139650191573046) (lf 1892553) (lf 1892553)) (node (lf 16040911015) (lf 9372026976508780085344) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3391789) (lf 9002983986652628320312) (lf 5033287691)) (node (lf 1974445) (lf 105564055633984) (lf 1974445) (lf 1974445)) (node (lf 1071978771065159822) (lf 1134992876326518812) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438291503) (lf 1130537656821645332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 10469212176) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 819750794793762862) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576181) (lf 1130534361507938372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12953313437) (lf 10939432976) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 10469670940) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457315920) (lf 1144014369366573110) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854497302006923448) (lf 7674584201973245181964) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 872488965) (lf 3260681) (lf 7674674279463350894614) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1144001175226966046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 138551887888456) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145161) (lf 1130511267736879112) (lf 16175145161) (lf 16175145161))) (node (node (lf 80999653353768227677749252) (lf 3359035) (lf 9076770976141740277840) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 1135017068199903304) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430984) (lf 963857187447865374) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040911023) (lf 140747555692566) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 3285391) (lf 47830836371475) (lf 47830836371475)) (node (lf 171528109367350) (lf 783712100156669968) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810643) (lf 1135002771931103278) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 1130537661385048152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 11677319203) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 131951999451166) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 1144019866924712000) (lf 942147) (lf 942147)) (node (lf 141304224719085) (lf 7231790287708884205582) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 7674728330355460833316) (lf 13221601413)) (node (lf 15906349229) (lf 1144008871808360492) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906181) (lf 131955757547606) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 1130531059214909452) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603750407) (lf 3342661) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447573) (lf 123156241842260) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 1116988376642601004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194345) (lf 140754334023716) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007677) (lf 864790088797028368) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 1116998272784269364) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 140754334613612) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369281669) (lf 688195) (lf 15369281669) (lf 15369281669)) (node (lf 17114325151) (lf 139649520484396) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1080973869248512072) (lf 7047258181) (lf 7047258181)) (node (lf 141304358953199) (lf 7674584203072756809742) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 1153029267886997542) (lf 11208351879)) (node (lf 16040452267) (lf 963869282075697204) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947140) (lf 8264916049926136627228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 1130531059349127182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250851340) (lf 3424599) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772698647) (lf 1080987066810892384) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 9371846803936382615596) (lf 14967038103) (lf 14967038103)) (node (lf 16443662515) (lf 1130522266074546232) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684861589) (lf 1335312) (lf 12684861589) (lf 12684861589)) (node (lf 1466523) (lf 16643620880) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1117024661063729204) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456441) (lf 9076734907762302648328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15503646887) (lf 774708756574732316) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 12080218164) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1008923970718318668) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751857) (lf 7674674275065304383502) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 9076870019049658892302) (lf 1106053)) (node (lf 1400875) (lf 864777994370547742) (lf 1400875) (lf 1400875)) (node (lf 1761415) (lf 117660629778496) (lf 1761415) (lf 1761415)) (node (lf 1908841) (lf 138003205521435) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3359023) (lf 1153051259327840312) (lf 11476787339)) (node (lf 1466419) (lf 963875879145463872) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 9372080982320913285148) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182190) (lf 1130493676490096662) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981046450943836164) (lf 3309923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 12080021520) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006221000) (lf 9371765740242601426990) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664461493) (lf 140754334285892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12886196380) (lf 131948912074768) (lf 12886196380) (lf 12886196380)) (node (lf 16980123837) (lf 16644276252) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 9371954895824997842998) (lf 17248821469) (lf 17248821469)) (node (lf 1040507) (lf 1153022669072302092) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 7969930271034297679894) (lf 1409392645)) (node (lf 59926403915789) (lf 864785697394393132) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270277) (lf 15033172044) (lf 14564270277) (lf 14564270277)) (node (lf 7449976939) (lf 1130531058946473992) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3522875) (lf 9076861048134287851600) (lf 95118293049483)) (node (lf 64325255864357) (lf 117658683621452) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1008893184392724510) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 828752501791981604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 3457393) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614297269) (lf 783720896249823248) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 9298122879135705120814) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 140754334449752) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078338053) (lf 12080144436) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 95669054717996) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 136352327434304) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 6051207674188580175886) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 8707800041680603316260) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 95668450983982) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 140754333827084) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911371) (lf 3391821) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 16643686467) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856315822162) (lf 810742496564248620) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16175177961) (lf 936839992360697894) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286299) (lf 3391869) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 105558753935376) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 9298059832039456702516) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 1130538762775740532) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 136352864305224) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099197104318) (lf 9076536752677232869390) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1368199) (lf 3260709) (lf 1153040263003439142) (lf 1368199)) (node (lf 16040452239) (lf 136351521988660) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114897932) (lf 7896017197248293535772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 698140415546802196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 3293529) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 1144037461594194016) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 136350985257004) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 1098979474550980664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832607389) (lf 89620801110032) (lf 14832607389) (lf 14832607389)) (node (lf 2056347) (lf 138546787287056) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 7379562420672666271798) (lf 15101321375) (lf 15101321375)) (node (lf 141303956283577) (lf 1153049057083326472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368229) (lf 900805692213452828) (lf 1368229) (lf 1368229)) (node (lf 46734412161093) (lf 131953475846196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1135030259721961548) (lf 7449944167) (lf 7449944167)) (node (lf 141304224686273) (lf 8560172033800502018062) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1153022669609173012) (lf 1138823)) (node (lf 3154468875) (lf 89620801552414) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1130480481410842632) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42332338626571) (lf 3391797) (lf 7969930296323065118788) (lf 42332338626571)) (node (lf 16308936883) (lf 1080969471201927232) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 7379508364282998194206) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1130511268676403222) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 3260777) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 622608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 8265006131814288850990) (lf 1007709) (lf 1007709)) (node (lf 1117027414004498612) (lf 1130534362313244752) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15033958558) (lf 139648916504592) (lf 15033958558) (lf 15033958558)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005191888) (lf 900825483691229248) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2056427) (lf 9002947933666353479692) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 1153035863883120662) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 963864884029186092) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638077641) (lf 17046683724) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 1130538755527983112) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3440961) (lf 1153056758496673872) (lf 94567463469188)) (node (lf 93091568025198314593337380) (lf 131952334995532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1117010365935960094) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 1130517866685792292) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985488007) (lf 3228021) (lf 100615985488007) (lf 100615985488007)) (node (lf 136902151184565) (lf 136350984929296) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 9298167915131978907694) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 1130538761970434152) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 109962706092076) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 8855446067257749012544) (lf 1892515) (lf 1892515)) (node (lf 9445872513899808129212) (lf 7674521152677973508110) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1153035864822644772) (lf 2617319431)) (node (lf 61026049777679) (lf 1008901984982138926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 16644964464) (lf 1663115) (lf 1663115)) (node (lf 68726792429645) (lf 1130493675953225742) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480967) (lf 3539277) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 139646433132611) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967054551) (lf 9297969755648862617644) (lf 14967054551) (lf 14967054551)) (node (lf 16175145169) (lf 1130533259983028262) (lf 16175145169) (lf 16175145169))) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1144019866924613648) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1135006070465986612) (lf 15101304989) (lf 15101304989)) (node (lf 141303956300021) (lf 7674584199774221926408) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10846928735012479320070) (lf 16107044931) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223011896) (lf 123156980039726) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 9372026963314640552008) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002337) (lf 7674593210272011567118) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740205138888510980100) (lf 3211559) (lf 1153029269094957112) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 900819991971561526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958097) (lf 7896071240443822080028) (lf 1958097) (lf 1958097)) (node (lf 1135039063399366828) (lf 1130494775867523092) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 1135039058432458864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 9298167914032467279916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329300565) (lf 140749837656120) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777399830) (lf 95668450738192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 86871887822876) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 900819986669961270) (lf 2089183) (lf 2089183)) (node (lf 141303956185305) (lf 6789041407241773760524) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416508041) (lf 1008895937198424092) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115941660810297348) (lf 105565330604086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1144031961552699476) (lf 7449927719) (lf 7449927719)) (node (lf 141303419248833) (lf 7969930266636251168782) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 548869) (lf 9482770504547611443392) (lf 1153040261392826382) (lf 548869)) (node (lf 1908901) (lf 1134992876326379548) (lf 1908901) (lf 1908901)) (node (lf 125357748953220) (lf 131953610063926) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257831) (lf 9298239994716249522262) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960357789828) (lf 3244331) (lf 9002947957855609290808) (lf 109960357789828)) (node (lf 1974447) (lf 136351656206390) (lf 1974447) (lf 1974447)) (node (lf 1958111) (lf 1008892084881031196) (lf 1958111) (lf 1958111)) (node (lf 62129856897071) (lf 1130531059751780372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 139654620758083) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1116991675311751214) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 1130522266879852612) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12819095695) (lf 109955995164688) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9371846809433940754486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360888) (lf 8559955859918876213260) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335443) (lf 3383707) (lf 9076861015148939018260) (lf 1335443)) (node (lf 15772000427) (lf 1134996726899245086) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 123158724870216) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016101) (lf 1130493675550572552) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 3211577) (lf 1153055658179723332) (lf 42334217707533)) (node (lf 1482805) (lf 1080973872671359048) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1116998271307874334) (lf 16174948553) (lf 16174948553)) (node (lf 16040943791) (lf 1130537656955863062) (lf 16040943791) (lf 16040943791))) (node (node (lf 98966516703364) (lf 3162479) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558581) (lf 2031632) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 95663149383726) (lf 614427) (lf 614427)) (node (lf 69826975260727) (lf 1130531064315183192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 10603749406) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 10603888670) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 1008911876090331200) (lf 942183) (lf 942183)) (node (lf 14020088513050675216444) (lf 1153051256375050252) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 1153012775078117412) (lf 13221568645)) (node (lf 11611185293) (lf 136350985117740) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013061) (lf 16912449620) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 1130494775330652172) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3195205) (lf 9076870070726705397868) (lf 17043571204103)) (node (lf 99517816152213) (lf 139648916504652) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 9298167906335885885470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1130537657895387172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851410) (lf 3252619) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 1080959575597105168) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 7379517383576880857140) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 1108015258960576620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15369347237) (lf 1335372) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 131952938975276) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 9372081002112122585152) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902398014) (lf 6125057700878335901710) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 819754099167117364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132727140365) (lf 139654889193596) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057873069) (lf 936833944174329870) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 3490133) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1135024764781297750) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 9371810775139363586092) (lf 14430134423) (lf 14430134423)) (node (lf 7986896947) (lf 140754334040102) (lf 7986896947) (lf 7986896947))) (node (node (lf 10478164998020038606860) (lf 3506559) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 1144024264971190288) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1117015864970575924) (lf 6510338079) (lf 6510338079)) (node (lf 141303956299993) (lf 1153029265873731592) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11745419399) (lf 17046986878) (lf 11745419399) (lf 11745419399)) (node (lf 17248559289) (lf 100067638165556) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 16643686476) (lf 15906676933) (lf 15906676933)) (node (lf 141304358904033) (lf 9076545759876487626766) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 1153049057485979662) (lf 548871)) (node (lf 1908873) (lf 783713201077731358) (lf 1908873) (lf 1908873)) (node (lf 1646727) (lf 109964048269376) (lf 1646727) (lf 1646727)) (node (lf 2023655) (lf 1135043460572610656) (lf 2023655) (lf 2023655))) (node (node (lf 9597722763) (lf 3457325) (lf 1153040264211398712) (lf 9597722763)) (node (lf 16174817453) (lf 105558217089088) (lf 16174817453) (lf 16174817453)) (node (lf 1712209) (lf 1117010365801742364) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 1130538756333289492) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801122323) (lf 3539297) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418983) (lf 10603446288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 7896026214343152943150) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028069) (lf 1130538759554515012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15100797085) (lf 5637693456) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 117658213859356) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 8265105215404137693238) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854496202495295672) (lf 6789149493632830849036) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1153022669743390742) (lf 1409359877)) (node (lf 1417261) (lf 783720904101576748) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 139651399532616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 936833943771676680) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 1153040265822011472) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 1135017065582231619) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1008893184392658974) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 140754333909014) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (node (lf 171528109367348) (lf 900805692213133328) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810635) (lf 1144009971320061998) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390102) (lf 1130538760896692312) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1400995) (lf 11678277678) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 16644292638) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 963875879145603136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 7674512145478718750734) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 1153029267752779812) (lf 11074183301)) (node (lf 15906218125) (lf 819750800632234030) (lf 15906218125) (lf 15906218125)) (node (lf 119310502109321) (lf 16644751446) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 1130533258238197772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961376916589078724614) (lf 3244363) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973625493) (lf 123151745450051) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9371729710346070769708) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 828753601303609382) (lf 17248952559) (lf 17248952559))) (node (node (lf 237595) (lf 3187075) (lf 237595) (lf 237595)) (node (lf 516139) (lf 136351656099856) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 900818886621462580) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 1130537662861443182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 98967723868206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 136352864239688) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106334) (lf 8560027918612425900046) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171591) (lf 3178789) (lf 7969930279830390702118) (lf 1171591)) (node (lf 12819226791) (lf 1008905283517022260) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 8855211860285916020764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1130533258372415502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225023080250851336) (lf 3539287) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424767508519) (lf 1080987063388209219) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 963864884029259820) (lf 16577650839) (lf 16577650839)) (node (lf 16577880275) (lf 1130531062167699512) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345237) (lf 548880) (lf 14832345237) (lf 14832345237)) (node (lf 2056371) (lf 138546787221520) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 9298239976024551850036) (lf 15101321431) (lf 15101321431)) (node (lf 136905775325369) (lf 1153035862943596552) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100617059360903) (lf 783715955829489692) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 12080283700) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 136353803845708) (lf 15369543845) (lf 15369543845)) (node (lf 141304224751841) (lf 8560117990604973473806) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7674521155976508391444) (lf 1138821)) (node (lf 3154485291) (lf 900806791725080606) (lf 3154485291) (lf 3154485291)) (node (lf 1892487) (lf 123158187999296) (lf 1892487) (lf 1892487)) (node (lf 13282160193960349040712) (lf 138004682096667) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 1153052358839484472) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1008911880586788928) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 8264916051025648255006) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1130494776001740822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 12214255632) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007624) (lf 7379562416274619760686) (lf 136354476007624) (lf 136354476007624)) (node (lf 1135043461982863588) (lf 1130522267685158992) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15033680028) (lf 16644333584) (lf 15033680028) (lf 15033680028)) (node (lf 12685058221) (lf 138548935098396) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 1117024661197946934) (lf 15101272273) (lf 15101272273)) (node (lf 2072827) (lf 7674728317161321299980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 8560226081394077073430) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 94568939356204) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012101) (lf 16107044940) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 1130533257969762312) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 3350935) (lf 1153051260938453072) (lf 95118293049477)) (node (lf 64325255864341) (lf 117653516156995) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 136350045732894) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1130504672546062372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044239291965446) (lf 3482023) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 900814488306286608) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 9371909855430677545006) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 1130533264412213352) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 55528894341157) (lf 12215148598) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 98967589650476) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1144019866924777536) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131228) (lf 6124994650483552600078) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3375389) (lf 8781587017975575740452) (lf 1105927)) (node (lf 61026049810471) (lf 95662612439086) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181279307) (lf 16644833376) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 698140415144149006) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 3440973) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460773) (lf 138549404860500) (lf 134702859460773) (lf 134702859460773)) (node (lf 12617996333166656897046) (lf 8264952087519248678956) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17248952557) (lf 1130517866820010022) (lf 17248952557) (lf 17248952557))) (node (node (lf 1302683) (lf 3416479) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1080969471201902608) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 9371846808334429126708) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 140754334679156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 11677564974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 9371909869724328706120) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 1153011674090078222) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9076861025044543668262) (lf 1122313)) (node (lf 131403384971431) (lf 1144013272338382900) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712331) (lf 8264952078723155656732) (lf 1712331) (lf 1712331)) (node (lf 1080994218402152620) (lf 1130485979774369812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5570207763) (lf 3342681) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 1144037459110920259) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 1135001672419541036) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 1130537659237564472) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 86865915133968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 1144031961552699408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 864791189650931766) (lf 1827031) (lf 1827031)) (node (lf 136905641238745) (lf 9076861008551869251592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1515687) (lf 89620667269148) (lf 1515687) (lf 1515687)) (node (lf 55531042086981) (lf 16644472884) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 1144037459110920268) (lf 7986815079) (lf 7986815079)) (node (lf 141304224555201) (lf 8781532962685419290638) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7969930269934786052116) (lf 1204359)) (node (lf 7181033515) (lf 963857187447791646) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 139650862661696) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621357445551800392) (lf 698136016694919176) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 15944059559941) (lf 3424565) (lf 1153035866970128452) (lf 15944059559941)) (node (lf 12282388627) (lf 1135012670153392192) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 8264952079822667284510) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 1130517865746268182) (lf 17114734831) (lf 17114734831))) (node (node (lf 85771907383428) (lf 3309929) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 688144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 9298023799943902789678) (lf 761883) (lf 761883)) (node (lf 1135041812513980596) (lf 1130537660848177232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15033958556) (lf 139646432993296) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 98966650126366) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 8855337980866691924032) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 9076734909961325903884) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 1153040261929697302) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 1008900885470511148) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399305) (lf 14362001492) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 140754333794312) (lf 15906726059) (lf 15906726059))) (node (node (lf 94568470126730) (lf 3473729) (lf 9076861052532334362712) (lf 94568470126730)) (node (lf 93091568025198314593337364) (lf 131948912148547) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 9298122870339612098590) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171728) (lf 1130522264732368932) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171532423) (lf 3277173) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622837) (lf 1135001672419213328) (lf 16711622837) (lf 16711622837)) (node (lf 2056395) (lf 9371954891426951331886) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 140754334580840) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773348927598900822020) (lf 12885450816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 11543347244) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 9298167925027583557696) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 8559964868217642598414) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1153040262869221412) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 1080959579020197934) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921869) (lf 138554572243056) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792233005) (lf 747682759824424974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 3375445) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 1008923975214694486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577667287) (lf 7379517379178834346028) (lf 16577667287) (lf 16577667287)) (node (lf 17248952529) (lf 1130534359494672422) (lf 17248952529) (lf 17248952529))) (node (node (lf 33537050976269) (lf 3539325) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548443) (lf 109956263641104) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1008905279020630068) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554793) (lf 1153011673687425032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144912193109418018) (lf 2031779) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581247) (lf 131953073193006) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1135043458961997896) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002305) (lf 7969741115451901263886) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188989884648439812) (lf 3227943) (lf 7969930289725995352120) (lf 1188989884648439812)) (node (lf 1433773) (lf 100066497495094) (lf 1433773) (lf 1433773)) (node (lf 1712271) (lf 900805692481929244) (lf 1712271) (lf 1712271)) (node (lf 1957999) (lf 828747553519894548) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1135039055815114819) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977364) (lf 9371954890327439704108) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329300533) (lf 140754334187576) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551960982613777399822) (lf 98966985670672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 94568469331996) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 7896107283534492270646) (lf 1826975) (lf 1826975)) (node (lf 141303956185273) (lf 6124985642184786214924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637880999) (lf 1080953531236483100) (lf 15637880999) (lf 15637880999)) (node (lf 125907571875973) (lf 109963377180726) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1144037459110920276) (lf 7986798631) (lf 7986798631)) (node (lf 9482770506747171700960) (lf 8560226076996030562318) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 8707908115977032499214) (lf 90119)) (node (lf 15637717129) (lf 1144003926019784732) (lf 15637717129) (lf 15637717129)) (node (lf 15302434948) (lf 16644489270) (lf 15302434948) (lf 15302434948)) (node (lf 16577847527) (lf 1117024664016519264) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3309867) (lf 1153035866164822072) (lf 1138699)) (node (lf 16174817455) (lf 1135007172595253302) (lf 16174817455) (lf 16174817455)) (node (lf 1826959) (lf 1144000075715411996) (lf 1826959) (lf 1826959)) (node (lf 69826572574767) (lf 1130533258775068692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1144052854756982908) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 7084369475098456277038) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028083) (lf 1130531062973005892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014031999119) (lf 10939367440) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 1008906378532192310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302812229816) (lf 8707529812508821061644) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 729663413244969092) (lf 3178761) (lf 7674584207470803320854) (lf 729663413244969092)) (node (lf 11745452171) (lf 1134993975838007326) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1130494775062216712) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217674757) (lf 3277113) (lf 8560262142076933308496) (lf 42334217674757)) (node (lf 31339638579237) (lf 1080973869248479299) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 8855337962174994251806) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 1130538756467507222) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331252) (lf 16912449552) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 104576584825608356753915930) (lf 1008901980485681198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 1130533263338471512) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1080969471202000960) (lf 843843) (lf 843843)) (node (lf 14020088513050138345532) (lf 5534689832924518449166) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3424531) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 15906218149) (lf 1135001675037114412) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 17046683732) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930667) (lf 1130504670935449612) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603766799) (lf 3260741) (lf 9076897092324469669996) (lf 25840603766799)) (node (lf 134702322573477) (lf 139646433067075) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 9371954882630858309662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 1130538757407031332) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870385950048390) (lf 3309943) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 1135002771930857488) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1116992775226048564) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1130538762238869612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12148056197) (lf 622659) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 16644407340) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 109956800544840) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544365527102) (lf 6789140487533087719438) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122439) (lf 3473695) (lf 8781478932684030279718) (lf 1122439)) (node (lf 11745452199) (lf 900818892459933748) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 6420241642551826022428) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1130522263255973902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 3359063) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 1135024762163740739) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 900814488574951468) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1130511270958104632) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 5637767184) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9298167918430513791028) (lf 8523604055) (lf 8523604055)) (node (lf 141303956299961) (lf 7969930263337716285448) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15503581351) (lf 17046683715) (lf 15503581351) (lf 15503581351)) (node (lf 17248559289) (lf 105565196386356) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 138546787287116) (lf 15906676901) (lf 15906676901)) (node (lf 141304358904001) (lf 1153012773601722382) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 9076861011850404134926) (lf 548883)) (node (lf 15637880969) (lf 819744752982736926) (lf 15637880969) (lf 15637880969)) (node (lf 15503909065) (lf 12885524544) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 9372081019704308629600) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3506477) (lf 1153049060304551992) (lf 11476770955)) (node (lf 1974465) (lf 105564055699520) (lf 1974465) (lf 1974465)) (node (lf 53331750395977) (lf 9371909845535072895004) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 140754333892628) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801187861) (lf 3195235) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 11543085072) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 8264961095818015064110) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104933028021) (lf 140750642249755) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15101075615) (lf 117653516083216) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 123155772080156) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 8855446061760190873654) (lf 15101321425) (lf 15101321425)) (node (lf 2056315) (lf 7674674273965792755724) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 24741897609229) (lf 810742501865848876) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 688204) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 1130517864806744072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 9003056057440805912656) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 1144024264971190339) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 136350045667358) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 747687708499165220) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256632915856606773254) (lf 3375473) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 1080949679992307728) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 8265105211006091182126) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 140751984590875) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1466531) (lf 11677491246) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 138549069316126) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1008911876090396736) (lf 1892581) (lf 1892581)) (node (lf 141304224522429) (lf 8559955861018387841038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 7969930278730879074340) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 819750794189783086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 138552827412566) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930661) (lf 1130538755796418572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448974183116652550) (lf 3293515) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 131952334995540) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 7379508371979579588652) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194321) (lf 1130504672680280102) (lf 16175194321) (lf 16175194321))) (node (node (lf 253979) (lf 3219847) (lf 253979) (lf 253979)) (node (lf 516123) (lf 900825483422728208) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 8855337974269622157364) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363734) (lf 1130538762373087342) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1135017065582264392) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106302) (lf 8707601871202370748430) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8781587019075087368230) (lf 11208417415)) (node (lf 11745419407) (lf 1008905279020490804) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 9371720694350722990108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 140747891392526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 3211609) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508503) (lf 136354475565152) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1008900880974053420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1130533261190987832) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861581) (lf 89620666875920) (lf 12684861581) (lf 12684861581)) (node (lf 1400987) (lf 139646433067024) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 1135043457619820596) (lf 1843423) (lf 1843423)) (node (lf 141303956283625) (lf 8781623031379431981064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 127005875364007) (lf 810737553593761820) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 1144031961552699468) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751809) (lf 1153022669206519822) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 7674584206371291693076) (lf 1204357)) (node (lf 3020251147) (lf 89620801486878) (lf 3020251147) (lf 3020251147)) (node (lf 15503908999) (lf 131954281152576) (lf 15503908999) (lf 15503908999)) (node (lf 1621357445551800420) (lf 138005084799003) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 3457327) (lf 1153055657374416952) (lf 1155085)) (node (lf 12282405043) (lf 1008911876090257472) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 6715398556030482104350) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 828747553654112278) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 3178857) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 12885426192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 864786791067549742) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 1130531063778312272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 123158188507292) (lf 138549404860432) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 139648446742556) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 1135043457754038326) (lf 17248821465) (lf 17248821465)) (node (lf 2089211) (lf 7969930265536739541004) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 8781587010278994346006) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 94568939421740) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490495625) (lf 2031692) (lf 13490495625) (lf 13490495625)) (node (lf 7449960491) (lf 1130534357481406472) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907278172292) (lf 3375425) (lf 1153052360450097232) (lf 774704907278172292)) (node (lf 64324987297813) (lf 123156241842252) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 8265105202209998159902) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1130511269615927332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 3539313) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 94563100622864) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 8855446057362144362542) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 1130534363923857512) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773132750418740527108) (lf 12214362166) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 100067101294636) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 6789077437138304417806) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9002947946860493013028) (lf 1006706695)) (node (lf 61026049810447) (lf 95668451049518) (lf 61026049810447) (lf 61026049810447)) (node (lf 12175328511995280900106) (lf 138553498501216) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 1130485979371716622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3457357) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 138546787287107) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 8855247897879028072492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177937) (lf 1130522264866586662) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269907) (lf 3441021) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 136352327270416) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1008905279020564532) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957162926262) (lf 140754334695542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724199943) (lf 16107044899) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 11677630510) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 1117024662405906504) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002361) (lf 6789149494732342476814) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 40133315338247) (lf 3326245) (lf 1153051258119880742) (lf 40133315338247)) (node (lf 131403384971407) (lf 1144013269854871604) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415695) (lf 1116991674103791644) (lf 14027415695) (lf 14027415695)) (node (lf 1135039063399415980) (lf 1130493676355878932) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570224147) (lf 3359067) (lf 5570224147) (lf 5570224147)) (node (lf 65425170161703) (lf 136355549306992) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 8855446056262632734764) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 1107986673805738040) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 94568939094032) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 136355548889104) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 8265006136212335362102) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 1153051256106614792) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368201) (lf 85767007789084) (lf 1368201) (lf 1368201)) (node (lf 46734412128261) (lf 138550545711156) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 136355548889164) (lf 7047274535) (lf 7047274535)) (node (lf 141303956250849) (lf 9076680867865308987406) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8560226080294565445652) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1008893184392585246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 13422395464) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551784008) (lf 1130481580922486792) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 42332338626565) (lf 3359031) (lf 1153040265016705092) (lf 42332338626565)) (node (lf 16308953267) (lf 1135012667535679552) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 1116991674238009374) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735727) (lf 1130522263792844822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966516703378) (lf 3342697) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 14362001424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 900815588086579246) (lf 778315) (lf 778315)) (node (lf 1135043461982748852) (lf 1130538760359821392) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1335331) (lf 10940022812) (lf 1335331) (lf 1335331)) (node (lf 16980091037) (lf 105563719991326) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1117002671636152384) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 1153035863212032012) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 9076861016248450646038) (lf 9463472261)) (node (lf 11611234469) (lf 1080958479508570156) (lf 11611234469) (lf 11611234469)) (node (lf 15638143177) (lf 15033172052) (lf 15638143177) (lf 15638143177)) (node (lf 16040943819) (lf 698136016963354636) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470126724) (lf 3506497) (lf 1153055659521900632) (lf 94568470126724)) (node (lf 101716973740197) (lf 16644333644) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 9371909846634584522782) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662138960) (lf 1130531060825522212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 3309941) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688377) (lf 1144008871808172048) (lf 16711688377) (lf 16711688377)) (node (lf 1663131) (lf 9372026949020989390894) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 1130534364192292972) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414894044026257412) (lf 13423108168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 11543412780) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 9371954901322555981888) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 8707538820807587446798) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 9076861023945032040484) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 1080959575597277230) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 139654083887216) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 1130494775464869902) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783713206178758790) (lf 3391829) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1008923970718318659) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384919) (lf 8264961094718503436332) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107210014928) (lf 1130537658029604902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10478020865789331144716) (lf 3359103) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 1080973869248479248) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 136351522127924) (lf 1826911) (lf 1826911)) (node (lf 136905775554777) (lf 7969741112153366380552) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10847144907794593103878) (lf 2031683) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581245) (lf 16644423726) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 1144050658216755272) (lf 15638241477) (lf 15638241477)) (node (lf 141304358969585) (lf 8560036925811680657422) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1188989885118226438) (lf 3260711) (lf 8560226100085774745656) (lf 1188989885118226438)) (node (lf 12953444525) (lf 100061195821110) (lf 12953444525) (lf 12953444525)) (node (lf 16040730767) (lf 7896107269240841109532) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574827) (lf 1130504671472320532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1144046257687216240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854937160) (lf 9372080991117006307372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727329169461) (lf 1130517868833275972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546511) (lf 100066497314832) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 95667980976156) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 8855337975369133785142) (lf 17114587295) (lf 17114587295)) (node (lf 141303956054201) (lf 6789068428839538032652) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15637733513) (lf 1080949679992627228) (lf 15637733513) (lf 15637733513)) (node (lf 15302459589) (lf 12214435894) (lf 15302459589) (lf 15302459589)) (node (lf 16040927463) (lf 1144052852273938516) (lf 16040927463) (lf 16040927463)) (node (lf 9482770506747171700928) (lf 8781587005880947834894) (lf 9482770506747171700928) (lf 9482770506747171700928)))))))
set_option maxRecDepth 524288 in
private def p33725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b42048e57225a0c1409f81f91f7339547d3c78b1851395e20481e300ee2ff272ac3e90b32066a3eac7970fa924fe49588a68013039c04b8009127e0b9402c805b00ae015472a9029229644b272ac2e500ee016402d80571f6a025602c805700aa06ac308912d1f7210c420c847508fa11ec23c8e571caa3f0413381f903e607d414280951f7a3ecc7db91530a8212d4013804f1fce0ac47d3515f835201440134fe7801600042f985cd22bd24fe00482e501ce01dc02d805700aa24fc8968fe71f523f6a7f3c2e5225a11f47ec8e5f1cba10c423a84791cc615042728103028d398e8a98c1f051602945dd493f80120b940738077012e016c02b80551cc624fc7ed817f02923f9c13f9162927f11f47ec843104fa24fa7ffc5e507fd398e17280e700ee015c02a800b0002398c138826f04fa07e40f981f51ffe3fac7fe8fcb0be617348b1814701f63eb4158915e9cc70b9402a800900ee015c0b9c1ab04fa099c23e809708ea11e40b9913b01f605540a3809509ca10240138bbb009e02847318fe5170d05ce23c84750c2209f4141847d012e458c0a48147083205540808103094610c40ce8e63229a05cc8a45163881224fe5dd80a5183d21264a78848924b25344924815902a24fa8b0c47508f213942a0515f8c3606f48aacfed1231060e2f680510805002617280090306039c02c805b00ae01548968fb52051450647f88c89fcb05b42a0418380aa0b940048fa901ce016c02b912d03063f6a7d4c17f0282008406f418380aa0b94004912d00ee016c02b847d1cbe3ea426f84390292308c20c8181030611ec30687d51fca1cac6164fa980aa015c02d912d00ee3ea489d80fb030205fc0c181471cbe13b47f291411fbe1b6c21d8bd3184e11ec7f187d522a31a1c616514180ee016c02b800b0002172c2fa91410c3611a405289191fc2202c36b886f03763f140268247023a062c1484fb588fa3ed27f6c94f10dd3ea603b805b00ae0154896847508fa11ec23c8fdd1cbe39747d48fe3097a3fb47ef86db0876455288bc4cd09fd0026073807700b2016c02b8009229611f423d8fb51f823f5e0fc81f31f7a455c7d9400985ca0a0c00480e7012e016c02b80551fae3f9e769915f1fb53f5e073807700ae09c41378fff03f207cc7fe91571f950026004859509be3ebe21c850e801311e423e847505ca0a0c02d805700aa3ebc7ee8e5f1cba00247d480fb028e13942a0859102da0672004c07700b6015c0048fdf087609f4102820b17763f147eb80a5222d3ebe23c847d08ea0b941418077012e015c02a81ab04ce09f40fa826d227603ec0aa8147012a10242728027181a2eec0508b8702da04642a08be9064a3982136c05500ee07d40fc827d0c2211f402b826d08322eec27680a51f5d09b602a826704da11e423a809709464544204819d02aa051c0808103229a14bc0b98374801312f403b805b00ae003400480010b960fec46388111096044c0ad819d0b323f9a8afc17f090e120c0cd8193029244ec2ad84e52299457626f84390831456e07e8374a2b30b5c09051578be6172c0058001225621de30d80a5123e06ec40cc81910ed4556301841909ca15048a9c591095505660ac8094a2a3128c04b819902a601dc02d805700aa11d423e847b08f2102421d814b0202040c8a6852f02e645247d48fdd1fbe3f8c25e8feca29309b413383749fdb003400085cb0be6186c88883fa98db028c0528c6c9f5f09c48a891491fda445c7d75151a28244ac809514f925623c28a6c54106be05d2475c8eb10c1452e7dd826f2051452613781f303f23f3288bc2b1222d451e010814aa26f44dc430514590c220944808588a287179c33a51418bea444a7dcc26f1f7144fe3cb81f10c16183c3ea513d835607c289dc0fb028144e65cf818d170944de4b08900a26b063c0c88b7aa267447c2c451318f2e15ec35687d2a25f062c5bf512d835618440f8512b8be6444a491c945124544a61cc91278f2a1eea892c94f1189448e48088e792c2239a890c8571205222e4aa888aa23f437c481511d91ce23ae4b08950903b2074475511b9762446660e818b172d445e006800b000217641fc81bd222b232447f8874913b22744a588588f9f1e5c3e75113801a00042e583f90c364446462894f123134561d583b51a29257e4af86bca21f1c5c886c5af0ea1442e865895a92bf257c4b0892ea21343e432b895912671af440fc81f126543e61c390f8a20f0c841b4827aa20b06b40d78374a1e31e4487842ff874a0bfa881c81f108203aa880c8b910af255442b4843a1e60f4a410c821108533a61bf837b19d143fe45c889b92aa226a87ec4af09ad438687086c0a1f7195c11d50f98aae195c3d350f7852e08841ca8374a1eb05342ab8162a1e7437c45c4d09874e0e9468442ff852a0bfa878c5570f4943be2f48404a1db21b4875c94d10f143a61e988239046230244bc935112d439e131892f1127258444950e5838e0842871c6bd0f4e438649890df92aa254a86ec14f07520f5c0be90db916e43664b08860a1af2594434c90b10d143564b0895ea1a70f5c868c95f12c222da867c3a7219b0df40a683d7014222fc0b290cb90422172678c14d0142059459dc0eb0b1b215c4aa883e87b70f6c67880a316750f6e05080a916d50f661ed834307b1162e2c685170b15) (ReplayFast.packedGroup 6 0xc403e5009808e05a4804519585f2461a8c9c41b0866186c2e5904aa32300bc0158f8aa31f247403e918d91fe20b218fc60d00ce106218ec31d06c20c7a8c5c03f2069462602e808900213f1e0d08fc6a30f068c8bc518583460bb40f08fe30c39460e43e9181928a20ea8bfc4df083145f60d181df22f73fac03e51798bee01840f051778dce1d843aa5175834603cc17581e102660b8e43f892b109d0b7e171835905bd45ce2bd869d0f9944c61e49130a2e30dfc1bc837b19b505262978529078a1f420a2c149003a051238fc73d00111c6607d811a8cf71c7c2d987188cef19ec2d88676a2df1e442a980a51f6e197411d916d92b2223649a888c9123230c448516b842a098a8b4c5ed03a5459e2f48716a2cb0f0c1e381f0a2c717b4203515787820c5a8a9c0fb028545462d785b10d5d45362f2867aa2570c9460a4c85814a3212871c8b5123d41be164811a8377068401a8233037540e607d8120a06f023406f5035811a02ea817c7970f2a2002814d10506ea1bbc15147578dce1c6a3a9c7530b721d5a80ac1ab2027183c0f8500d92ce22ce1aa88c3116522864a588a0a0171e5c8825009811a02e249cc94f1271401e0d68223004d3ff617681e09fef007c2e1493d90e624ac49e4ff5852e0dd27f9c1ab0c16170a7f8c1e11fd743ac4134fe980f621be4378fe7929e20a27f1d0eb122d3a2e77a82b11d15255e261895711c3252c4704fe18f22438a226c44d1fbf01142024fdd8b861e6437685409fb7013c2024fd986aa22dc4b088aa92a70e9c1e9481b92a6206c48185869faf0fac1fc4fd3806a00f47c04fd1834206ea3d1c7910f453f3e03280848f431e443d046e98f321ba27e6c3eb0b96107c1fc4fc984860dd2374c6e90a813f1e15885cd007206f27e2c5cb0846186a7e0c32910f225344514fbf81f6047205fc57f07961f4a05ec0bd002a02fa7dec49701d53eee7d785869f731e5c2bb874d0fa121de1d388769f6f0e2432e87a69f6b0dfc2a485611f6716247d7c3d71da7242448588be8f771e5c1df85710fd21f4430383930ab21eec28cc6391cb911ce2b88ed288df11bc28c84729f5b151427c85829f57154c32a90e29da71e5c3f48e69877e1f4a26bc4d7103a2192731c4590f3615ec35087d306c6190a72ec7950f721eec37385e30b85047e08f80170249202e027840089cf0044405880881230084048814709ce150272cc5890f8e21c686a890090230f243ea40778bbe0ffa005c5cd037500261e287ce800f001c073807700b2016c02b80091f7640a40fc81f303ea409c0058489206d002e81a85f30b9a40ac005800122ae186c8178919101621bc0de82b10566405481c8591809e17a42034009800e016402d805700123ed204ac77310090026004800700b2015c23e847b1f81002604a81f503e607e4003800900ee016402b800b000211f47de8fb31f6e17cc2e6861b1232246c405881110de229c0dd832b045a08cc1e782910dae3efa21dc4dd0831025613781e3000e01dc04b805900ae3f5c04a41038e62167c30d40078012039c03b805b00ae0154003843b1da63f6c76a859102fe21840a48143078209a4080810306ea120c24383df08f215022c8c17f1daa3b4c27584ed09ca1644204848309122ff4614854120de18a423c8c2707720a0c3ea915117a5164627284ed09be13ac0bf840909062ff46148541066e1e2c1f484798336156c0c9443b80ae016c003847d0b2210ec7ee85951f5d10ee23e8057000e016c23d8fe308f211d402a859108763f7c72e8e5f00ee21c47ec8431083216e47318e578a82040c25c48718be6016c02b8077001a00042e5911322ae186c23480a51f8a24647f0824710162eec5e088c509460fec2798bc28b23015c02d800708fa397472f800900ee13ac2728475081215045fe8591027e066c14784aa904b0a7c1ba443b88760f6e301841881630a5c18c400781ce01dc02b805500160004308800707b60c5443881f903e6209426f8419086621848008ffd1f9602c47f8486182fe05ce0b980de904b015443881f303f20f6c18a8305000e039c03b805900ae002c00088251fd640047fe8fcb0bea173430d8919101621bc0de81bb054a0ac40528fad222603ec41a8ff0904b05fc06f8021028610245d08bd31852053c1d9878b02f20fa4430819b181a20943f688b7185621de1bf83d690e3078c1ed4835809e0482407cfed11490f6e0048055225a09f45db80a517fd05ce0108142800f184403b805700aa11f40038173225a0c1418a81f903e60f6c20c84df027e3ee21edc47b00aa002c0008439086210242528fe91fe63fdc7e48ff50bea17347f3861b056224647d5880b01f621bc0a181bb07b608b4148417383c6001c03b805700aa05ca136c1532299001e23e8611001201dc02b80550016000472b841908f6128c252843b04da44b4182831506220c2c0f98fd3000e40247e880b18b9617d443b9112800f17e472c8fcd000e0fa480640078bb239ac734800b000e0004148819d045a0e6c0ad81bb06ea21c4121880f200e20d423480b087b70fa40c582890f160f6c5c94e598b9644ac8ab861b08d2396c72c8fcf1f8e246c40888a706560f3c148819d04860e6c1ba4fd3a016404c8ab8fd284db078c30880551cae106421c828304da452e07d81469caf002403b805509be)) (q (ReplayFast.packedGroup 6 0x1d5e01f808480ff414403f820b23ee1d5c2d1859d208e45ec7c5800701c207e47e5904322fa01f4128882d11fe220490081e1204e0b948f0817f228e037a8bdd04722f61d5c8fd91f2a2f745ec3ab9203204e47fc82c91f700fa20b447f88811ffa47328ffd1f70c06168c2ce84ed083210d482585d520ae1b9c3aa82e5062a410c02d91fea4071d5c8fb805900fa20b447f8881239a48062d1859d222f0bac0f044038096100a3bec2cb05820dd23abc757222e1df27fec1a31ff9445e3ab86250c5a18840fc90430346016c20c91e123ee01f4414882f105a253c45a88ff118a23d444081e10bfa41643b4875d209e445c82b51e185da0bac8f090588cc318cc33051f181e604ca3abc75722f7016c8e6475783f2410c3ab905923ee45ec2fe81a323e147f630191fca3ff45ec0f051fd887e45fa8fdc5df0096475a8fcc05b00f91d5e0fc90430eae47de01491e38062412c2ef91d7886a100a3abd1d70876413c02d807d105220b44a788ff118a220445491e300b6068c30081e1065217ec15290550eae1b2c82591d98bbe47628fac4e30a8146e60bf90368877180421f843a826b05a402380b880ff414403f81349fe309a41218093045501fe2d1859d00fe46e482c81f920861df402d82ed1fe147ce82d904b0ede175482b51b9a37201fa2e8c7330b8501fe2d1859d0ba241640fc904300b601fc41688ff110247c28f4c2e503e1476e37583748ba316742e285d123d2413c2d181f92086016c03f8829105a253c47f88c511020784172820b23b6411c27691cb204d47be186831306e947a6301843f23d1174682985d123de412a8f8c1e105da475a8f7c43500ed47b645a89489193253c48785ac8f6719c433a87b31f91205640a88c8928325344a0477d8efa411a8efc77b20b5468e168871a8f031b6482d4777808e05a40478241016d0fe61f4819a826b41441fc85db026a413c3c091a3208e1ddc82b81fd2086016c03f8829105e253c45a88c511ea445a8d1c781026a413c2ed8081105220bc416894f116a23fc46288f5110207e482181a300b6445c82b875d1ffa416288bc603222e10d482583eb0062468a88bc41923be445a8f5c76f20b51e068eb878120b2020441688ff110207e482191d18346016c7fec5fd1ff9020603f800101011e0609a904f0c06176c3c0904300b601fc414882d129e23fc4628881115247ac82391d1209610d4369862ea3d7478c02d81a30c06176c19481e1054a17ec3ab905520961b0c8ecc4350c5d1e0609a904f0f02000402c8081204e20a42768315129e23148ed4781826a413c30185db00fe20a44a788c523b218bc21a904b0062469482d91e520ad04d6301843f0832137c26e902720b2016403f882f105a209c45a88ff129a2524454884d23d61e0482382ef026947ae2ed91e9a3b218ba8f3c1f920a1479637387ab0e294766368905a87f3414482981f920860fe48ebc20b208d47461f5803107f6469425e875720ae0b4480b43f980b64744827860300fe20a4416894f11fe231444083f923b20bac176902720b213b48eb51d9834607848e9c5fd237241621fcd1d323a2413c02d807f1052253c462882d11fe220445483f9204e4764176905909da476a8ecc05b034607841948d810bfa0a9421a90590eae412a1fcd1d100b601fc414894f118a20b447f8827129a213445482eb06520a941fc51d3a3a2413c02d807f1052253c462882d11fe220445481a305ca078419485fd054a41648ec8c290eae474a8f1c2e505d6476c8f0c4ed204d1b260d1860303c217ec82a86c90f9618bc204874e8efb1df482d51df897612fc8258fdb202d47761148374a3b7180c20c8755086a1b9c82591d520ad3f9e7f388c4a3b3180c3a191d78eba106482b84352096475601891a487f3016482791d520960fac01883fb07f21d5c25e846920b2405c7c584cf008e04cc07881690245475621a8c288eaf00c48d290570bba1d5a8e9c43520954746301843f0832137c26e902720b2016403f882f105a209c45a88ff129a252444088a9109a474482181a30bfa0be40f051d18c0610fc20c84dd20b2137c81391d305de47428e9d1d1026b180c21f841909be409c02c84dd20b2136426d84cd1d763ae41958329026a04cc1e782a502ee03cc80b91d30e6217e482a84810a82416c2cb816d032d474e37086e320ae1dd42ee871aa3a307f4823444b809e112a8e7d1a120a947360fc90428897112c20251cb83460bac7f8cff100fd470e0b480471f7d46e63b1905aa36f0a9419451a9a352019c7ad51a9a372470c20d842f00e601c40369043204e3f2c0708f8b238a415c8d490172392411c460d04f236e413c82383e31832416c1ec859711823154461890d0b15472617582b5238f3f048c351c5802643ba8e1c05500e601b48218fcb0bee03847c591a9202e470601691bf80fa46f641788b5123e186a124c24904820dd28ddc285184d46e682580671eb6109c018905300aa01cc82185f7231e46ba8d4c013003a46a28dbc77f20b546d62de86aea367004c00d85c720a646c612680baa35f171c30d51ad805a405c8d5c0fb232200a48d4c1690239469e0d185f70b5946961f585d5234712ec1fd51a18f96416a7efc4371fbd467e2fa873106521b84152871aa33b12f41fd519b8a2a1024288519980b204cc001807ca32f) (ReplayFast.packedGroup 6 0x46b403f831320b217d418680710c2220bc45a891f1292186c8d7861d0b3e414c358859310ff06ac138863903e21abc17287bf0e5d164e03f90590bea247c30d85c920ae187435891af20a617142cf89491d763ae482d83e90f5621fc401856f0b26395c22c86709caf1ba472b487f83561efc2bd872f102247a2427c24d22990c4e03f830d0c223d6c823831523fa09bc82a8fcb0be6015c43f91ac861b03248278f5b208e01fc3099027060a41641868210860b133c182430d80fe184c06480730c22106422881ab1eb6409c02c8ebb1d72213c8ec807d202e46443bb91930dc216742f9861f20aa1ac4138901306260c348f7824907be0a428c9cf5b204e016442791d9202e411c03e919102d200a475d8eb9123624ac4538073035604748c98021202609f405b51a187d206728c9c2e506260c341948249054a048e05b80210245213e03f8613019201cc308841908a206ac823882f105a22d447f891f115221fc2ce85f30c3e4154358827120260b948d083290d5e213c2d8905b0eb6415c15a9017222f013c203487f905a23fc454882f116a247c03f861b235e17142e4905320ae1b9c82d875b0f561d548db8716909f46d43a746e1809e01fc8f5861a819301fc7ad80c9099a137482c84df204e0c1482381f52086465417c887910fe25344958827109e4662182c2ef23be040e2fa810281933d6c064830500b646a2182c0c91eb601fc37090272326469c82c85f5060a476480b430580e201fc8a582e5060a410c0d181e1110622d448f9116a34f1b84813807101923d6c03f860d061245dc0fa914b20ae410c80b85c90bee00b430d9111234d464e370902700e201fc417882d237222d447f9043123e22040d185f703c20b940a380170c36464c2e285cb080a412a8d3c0712296405c03f860d0f0245dc21990572096172426083fb87d60fea88bc61b2326172482b890f8ef2144a370d117019201fc414882f105a253c45a88ff121e247c44091b92086068c2fb919503be461c82c82e50eda18348bb87530eaa415c37085c90c32468482a825b0d023f2c8d3806d07d6474c20c51b983ea032682380c9241e3d6c02d904300b2409c02a80571f9609bc040800723723e2a907d20f208d48563088210a41f032488bcf5b00fa00c4016904b202e10cc40540c99eb601fc41780c9116a015402d805900ae247c82190271f9618441378419062a445a064c07f105e20b445a88ff123e22040648071241e41642fa8ffd2326410c909c6110831483e03f860d0f02464c2f985f720aa47f482151cf83460782064c82d11fe220441788b5123e01fc81385a9208601cc30880c90832445e82c85f5232516a60d185f7222d032630690271eb620bc45a891f1052253c03f8eb900e6106421991932096169c2d485f3006241541388489090a44b47e583130312473c4048bdf175a313409580c9002146a60fa90429fe318f47f85147a35205dc0639146a3fb09c418a51f5a3863e2c8c891b381c201ea18ac06f03560c5480951a980fe006c8d991b1235147ae2e28406a3cf1f6414851b785ca46da8f2c5e323c947862fb81a303c2220c45a8103923e252408151df916a20bc42991988d9301648ec86c923e120d67e2861b2096172482b82d110694766016807ca35b46b403e51c580fe01cc8e290432392415a8e9c4332095473e3b2905aa3471b9c2f491a2a1c720bc8718618a2eb1ab44084fe79fce01f2828c4e923e93f6e03891fc80ff4144105807e925b121c2a0478180e213b420c469380c245d203fd051041a01fc20d90511eb61a4c3c0801323be413c212920e8f031a4c7ad91e72086411c828860300fe106c20c84cd23c21e0482b91cd20b210ec3a1904f084a412c2ef8fdb202e0b7c15a8be48f0341448f58693a3ce410c8238f5b0f0201c4036902705d6474c349831d180d1a4e03f90510bbe412c212904f0bb6414c2d99047204e479c82182eb1f96016c30184dd0e9e1efc8e781a30bf6096c31981e1125a1a4a8e9d0471eb61e04038902723ce410c175806d1f96016c0d190510c0601fc20d862f0d621b2c369905520a617ec12d863323a607823c0d1e72086411c7ad90510c0601fc20d8419099a47849099057239a416421d904f084a412c3c091d8a39b016c2fe91cca42701fc20d90510c0617743c0862e9cb3158c72c521189f2310a907d04b241b177c202520b879e064a904c2b51f8124864a78920a40f175426087049f830bb47e08ffc906f253441b4929928a24a28e9c691125b220c45a892c8897177c22551cb808a0212455c96111560d52364c84f125620aa03fd05100fe082c039904300da3f2c0338f5b00e2409c02a80130036411c36491d32395478e31285c2a3970bac0d181e110f2253441391e300f91b268219047204e0bac8e585fd0bf6416482a86cb240e413c8ec904b006201f4414882d129e23fc4628881234a415c82d85dd0dce1b228ecc60323b1481e301843f09ba18bc2d991a10e9d472e17581a30c06472c0f080e110f23e2c4a6882700fa00c4016904b202e177c21a81690c5e0a2c05b444d889a412a902c4bf09fd480e1ca82e0a3ff15bc2cd46c38bb618e43618674a3f70e6416c51f7808202128f9c7ab20b547b68c180cea39b3ff4371873123da220a8bdc743063901fe828807f041a3d6a8a3d0371f95))) (q (q (ReplayFast.packedGroup 6 0x44c1ba858102b60f840ce48c1800610dc8258441209e106c204807f0bee0b94001813100ca051c07d884f861a405a098c131109d22a6296848a90ff17a47ef484f8006082442746158d661852171c061034647c41719178830f000c03f8029008a412c2118186909f000c813904300c201fc427841b10fe413c211904b008a000c453c067010921fe813904300c2213c20d8003109a0c74821904705d601fc0018c0700ce416c3b891f720ae472480b484f909e413c813800300fe411c0989043034617dc1759179110622d448f8fc50c36412c2e28fde90bb00ec0c3412382d2048a427c0030412213a429c5f503e24652427c07f0006213482c85f5089a411c1838102909b110426e831e906b0224068482d8bca100a408c3c121ed202642e8355121622c23d7c2a502411b860bf80de8d9322d4441463f80823f3a180c30106e9164e2c99046889b000c03f85c50b9611322d1c6d5049d167e7f186188b27082400144e98aee2042189c6070c72170a186c03b1f8a44440c343079ffa07c67f1861a826307dc001410383ee410a001cf5b00fe000c20d842f209e040c02a805b00b2410c813861122fd040e0018103064601fc7ad842f1181040e7ad807f0006109c8258103024b106c40541038006106c7ad807f084e412c217904f0206137c03884190b5e0ffa081d0471eb6405c001807f084e412c217904f204e03cc08184cd09ba41642fa82ef0266214c42888b511fe252445487310dc6415c2f4905b0ee2467a081c003083601fc7ad9047202e109c8259027238a184c90a84188193130c04ac903010f255446f40039eb607c4821805b00fe07c482185f7024a1334064904f1eb6021c80b8003204e13b4038905923c20b9489d810320960254370410380fe3f1404ac91d11fe20b40bf91f51f95000e04390171eb60324827810303e2410c03f85f70626412c001861b0c3a46bc2e486b120a6415c2c9919100fa20b447f8881232a41643b091a28007021c80b807f1eb60324827812503e2410c2fb83132096013c0d184cd122e24744a688ff109a21e441681df00fa020412880032322451c09840879eb603248278125020607c4821807f0bee13348ec882f116a23d448f8949240a140430d861d20ae16042cf86b1010e409c27690590e5a1efc82d83e50129021e7ad80c9209e04940f8904300fe17dc189904b23b220bc45a891f0c36187435884cd11ea481482b91af20a6164c7c581a3105a23fc44081df04a21684413894d109a20a44a78809005a03cc00881312312021c0bb8fcb00da037a182c7ab0e2d07c60fa8102830f0fac2e5919c820704942668f5b00fe061c02a805b00b2015c82190271f9606ac30884ed04de41640f882e5027e040c45a882f0102001c81b8f8a830f03248278f5b00fe04940c3830509da41642fa831320961b8448e88ff105a46ac03e430580fe184c182807304210c16092807f0192413c8238f5b204e0c1482c83070c1a138c27481871d763ae418685a30b3a17cc2fb861f20aa410c358827103e21d0c3a686af0c8218fc8f7854120b60f7c3d787fe8b4701fc18986e120950c3603f8f5b0192413c813830520b2183409284cd122e246c48e894d125623fc426887911e220b42d4850100fa466482185810006464417281f1026205a4141817703310c1e03f8613049706ac1084187a08e03248278f5b00fe0494266901723b220bc41688b511fe23d448f89491102481428090570b02061c27684eb00e241642fa8ffd0206186c8d7861d20860b942cf90530d6206ac30881f110fe0a0c408905b0f56200a0c3c125099a03248278f5b208e01fc80b91d9105e22d447a85010b02209c4a6884d105a23fc4409027060a16a436480f320b2410c1728131035601cc0bb90130506066a092c0c9209e3d6c03f830d024a0c1c82c85f5030e03ec03881f52296410c17281a300b6078444188b5123e20d20c3c30d1eb607d4821805b00fe3d6c064904f202e0c1c82c85f50626412c8ec882f116a247c30d91af20a6187435885c920ae164c7c585a3105a23fc440830d024a07d482181e105ca1684414894f101201c40168147028a00940788101002202247e581870495164e8f9884e860f04941868309060e405c038914a860f0c3409283091eb601fc306917703ea415c82185c9059717dc02d91c0824b03248278f5b00fe409c02c85932086049482c84cf05f24782092c07f204e0c342c990430bee3d6c064904f00b20c4c825830723b2405c03e802923221b8448b894d10f2461c1728ebb1d720f8c0b487770326047409280fd067a0b2c3a983cb06e90c1e03f85f7105e20b445a88ff123e220430d91950b92416418390568b2707d4186430780fe0c1c821882d11fe22048c382e50c1a45da183c60f060e45da186c07f0c260c3410843138062463c7e2430d861a01c40648f5b00fe184c0d586110832114418990590bea164c02b8fcb04de07c4188830b114e405c07d804f004e092c046891d1f1623fc003882d0101229e186861100e206ac7ad859300ae3f2c13781f106160c44172807f062641642fa86130192106422890470496246c48e892b11fe229c416832901020ad400390571f1617a47f8c04b080d092e03f8ebb1d72186c8d7861d0b92414c358905b20ae3fc43d58375049619da2c9c30d1eb6) (ReplayFast.packedGroup 6 0x44e6851804b241944b62fd805b01ca442612d807b220f3fac0ef50fb88fa403a87ccfdb217943de11f8374a1e33f5c8888618a0df00ec15881bca0b7018417591cea0b300f42ec83fb0562232c40c81bc87f712f41fd432d85623f1c407832ca0af018c3ab504fa01a1f0a21bc437209d10f60de905e886f0824848843d086e409410682032182417c2fb8fc70b9a3fb448c861a887b415c859843d201e017c21b9025041a43042fb82090406424482f8fc710da43ac0ef825b08f6431282bc41b041a430420f891f214510de0338437217a11048fb50558896428a80bc3e9219110de2788041087a07dc83a8067010a106c21b8443202e4302829c6cd219110f610690c120a6428c21e841f208d409e349903e887b414c851820d218210f48139046a0a710dc022904b80c60212823c47d216510f60318085041a07dc8609075209617dc7d190471232449401b843d2165412e01f90552166412c0fb820320ea417c2fb90572146107c829505780c610dc042505580c600fc21e8084a0a700f42e6861912323fb47e8822d2315413e0fb9074a0971adc24490c4a08f080c82f85cd0c35410e2e5861aa04f010c020803f20be40947d18037119620647e382092121405e04190a3217a403c02f85cb0bee082484889450226186c1759025123240fc7f680fb0406417c3d7c03d0f5e06f2809c41b086610e485190b30d6e23fa7efc5f703bd3f4e02d91d884f309e4305913c9f97009c09b80de9f830a9408f4fb9831a2eb27dbc88d102d3eae2c3883b12053ea614b82d89f1708a42e14f5b8a6614e42454305860a395a75dc57d0311023e320808f04553ae61e1819a9cd311847e64cf1878a0dd24b0c15b12ab16040ca494f8ab211324a6c5e50ce1252e03085a885c70be426782e290a7172c42949498b8e1ae430c49458b96078247dc5c90c3500de01b88fa926b17541fd492b8afa0f0c0c440118022033a48fc045114d245614c810480234604008461f8c3e167430e491380ce0f6a488c57f0311242e1e091069213118c7eb48ff8b96186247ec609083123ee2318fcc91f3179420248f78c4a1da43ba86f30b8523d612d80cf2306077a3d9c5e30f65024600d809091e717dc8c248f180b645f2477c7911f5523963c8910891bf0e1c6784123808e048a183c5f7060d236602d8fc091af0e248b748d380d23ea2430c06910c1233e0d5913e919b0e2487d48c785da4732462c05b2411230e0309200918303f4837400b8342002a3ddc7911f6d11ce3dd8472916b44d489c4163829a058a0bcc14f02f105f60a7817c8f531e443d441b9834206e20dfc1a1037d06de0d081b6837b06840de4165829a05920b3c14d02cd057e0a6815e82c305340b042ff864a0bfa0bdc14f02f5076e0d181da83bf068c0ef41dd834607723e1c7930f851f263c987c88f8b1e4c3e248b18f2243e23d2c7910f491e9e3c887a68f8f1e4c3e348af8eb64792435c8c310d5217e461885e908b230c42248ad9216242244fc90b11c9221e48588d88fa322d43e8482f916a20ba41ac8ff10691f4e47f87d2910b23fc479485191fe2142441c93511ad210649a884081f3252c07c483b92aa20ea409c955102521fe4aa88d2908f2584423487992c2227a22bc94508ad20364a2880c9067253c41945ad922a16b242ec9130b59213e48885ac8a4f23f4293484b91f6149a423c8f70a4d20ee47c852688af233422b4835919e115a1aac8b106a9205e4578354902722b41aa421f910e087a406c885043d03e642380f88023203400847d3902600423e8c8170021174e0d491688377174c0dd47cd8f2e45ca3dec0391fa51ee63cb8e688f6f01c48ae410582ae0412379c7990de508ae0d6822a8f6b1e5c3e647818f2e1f42321c7970fa505d60a9817483a706a40e945938f36190a281c7950f7113ae3ca87b6889b1e543da42a3835e0a8a0c4c15503110f863ca87bc863f0e2c878430d8af645d213ac60d0f0104c61e28fb8817f1e5c05f410380e644b2078c5f7022501fe1b483630631000e03f80f10262040c308878120b217d400180650832137c82784eb09ca06ac75c8ebb04ea412c211830d202e010407d802708b61504182c16d1f7d09d607881310006061e03291ca820703c4081813109be413c03f90430bee000c0328085008a010482590170227108c18641038b26000c0988103209e03c403284190c1241542d785b9063e416403f90430bee068c17681131f96061c0ee825110c1061e22680030262019403f888310f222d44a6891f1146185c19486b3054a416c82991f7202e0ad482b87710609044e001813100ca017c12d8ffd10fa251441d8085002e00fc0a18f8b02ee20d2081c0f1000604c403284190b5e01fc821810308463f7c825410381e2000c098806500fe17dc081861b1232253c46280850082061c80b4103800601fc2e485cb20ae21fc82540f18006040c20d8003086e412c03f80f10b9604c40328eb91d761024089804101f6454c0a383c303c2017c7e580d51f7e04840138397220907862fb81a303e20782089c41b00fe000c21b904b0bee1104427904e81e32304821813100060b94220841b20b601948968611035610dc825904f1d7201fc75d8409028e051407880fb0202459480b803b097a217418688c5118e17cc4a7892b20aa23bc42582750a06)) (q (ReplayFast.packedGroup 6 0x2bc05584e708c61174232815d01ea042c85188b30306149c20d80cd0ad2159421984fb217906de15881b687f70fec21ed0b3087311ec06743fba04a10dc7ba830520ea00b48078057019e039403c918d123a0fec35886cb218217dc216861887f710e486084371eea4094016830520ea0b2c848900f00ae039403c882721d620a47f6916504a2076c175903f07f610ac87c43fb859642441829075086e3dd4812802d201e015c0728079104e43ac4148fed087243048b2825103b60bac81f91251fb642f41fd90a3086a2d3c1028325087945961488205045a3f4482f4439886e3dd4812802d060a41d4807805701ca01e48c6891d0bee10b430d42cba04a082c8609117041643041829075086e3dd421c90bd085e0b2a8aed18d123a16c62fb861a887310dc7ba900f019e16c407290b30b2a1b3c21c84aa888b111425545b18416430418290750bee10dc7ba802d201e015c2d8807b228f463448e861b222f17348ba47af8bb21eba87dc3750dd71bac15150c591d2134a823c43308093f3621b80811ee916c606784370b623dd23dbc5ed00a2101a320c64104550c1618281f921810c16067900f086e3dd418285b1086e3dd402b81f30f5b417c36dc02f00f90c1618281f320bd0c1606784371eea0c142d8c42d090b11ec8594305819e414c0678271086e3dd430585cd005e20a47f681bd054a07d484888f5218e3f1c812810300e6463448e86131e8e3d0c23d8485090216c435783c50f021eb485e861f0db623f4228804f0bd23fcc375830506351eb63b8867b0f5a150426d86e90f6d16c62de85b11f9a1c6c3b890c89f9b16c4067847b231a24743098437217a187c36d88fd222e114272ac5410f6f03fc25c46db819e11ec859882b229e20a489284cd0812140424a8fcd21de428a30ec5bd0b621c6a067c0cf228e403a067c0cf218a1b6c86087b70c3a417c72a85cd0be6186435b90b3086e3dd402b90fa9cab1edc8ae8fa3086e3dd448e918d229a10dc7ba915d1f461edc48e918d2026403c86286db2182187482f85cd21c6411a067d0c9086e3dd486286db218245747d187b70c3a417c2e690e32166033c81f817f1ca9451e36d90c10c3a417c2e687b722ba3e8c86285f3086e3dd48de90138056015c8d9461da2ca431436d90c10c3a1adc85987b722ba3e8c21b8f7500b6451a30ed16f217a18748c6891d0f6e431436d90c10be623fc30c90a30b8a0144809516f8c3a463448e87b70db64304862861f0d6e45bc859461d8f6e45747d184371eea18748a6c00701011876067903f0f6e10dc7ba915d1f4600ac03d80e701c242cc807817f2299033e3db84371eea45747d1802b00b201f43db90c50db643042f9918d123a033c85986b70c39404e8098404a2eb080482f516fa2de428c8b9c431030545be8c6891d218a1b6c86085f31f89033e067905f086e3dd402c87b722ba3e8c862847d201e44248b2c1f320e9033e21b8f7500b21edc8ae8fa3218a1b6c86085cd21c6033c85950e3805617cc07386b721c601ea067c4371eea45747d191650db643042e684371eea01643db915d1f4600ac86285f300f620a4413918d1fda20dc48e800b0c3208b435890c908fa403c04480cf04a20fa414847b78db643043db903f22de417c2e69172a2df10dc7ba841b0db64304213818321451ede8ae8fa30db6430421b8f75085a42cc21790bd22de43143db861108fa41d4807805b04b602248f69162a2e745747d186db218210dc7ba842d216645bc015805900f210dc7ba86db2182109c851841b22ba3e8c01588291fda06f41ff880b0bd2409415b90c689b7136c26c8540a2df10dc7ba916581c243ea8aec6db218210dc7ba915d0836109c851804b0801457621b8f7522ba016c83a81f5212210dc7ba915d00ae403c046805b20ea06ac02c903f00aa1b6c860916520be173486285f304de040c7e5847d0096011c85990a3204a1adc47f915520dd457636d90c122ca417c2e6915d218a17cc21b91bf1ee945a61f1819ca2cb457421b8f7522d2403c02b807d22d2459480751698092091481a5165886e3dd402b86db2182431441390eb03e641d48b1c25b1fbd457621b8f7500524572201c43108054576017803120be458c851514d9caa432289fc5950a1d111e2ef8447080543be02790eea0ab11c4813c883109524b621b8f750856108482a90bc9213120c49648f5856644fa370c5dd0ede18ba36dd0c5086e3dd437086db1f46082c0fc909120ea17ec4849027201e022407088f4a04f106c21b8f7500da0f6c23e84cd2166108421590a3217a112c7ed90272049242686281f920ea10dc7ba86db1f461b8448490b3228f442487d51398bb23f5a884c5fb005603848844909840a417c21b8f750db63e8c01586e101ce44e403d8829224a242403b90a2a27f175c0de5139883610dc7ba86db1f4600ac37080e700f620a48928909086a428a484c5d9121123c614b831a901f203c19446e1886e3dd402d81f920e91b6e86281f920ea17ec21b8f7500b6081482f86e10db623c40ef825b21f523c621b8f75005e22048c6807d083623c485e8425227123c62ca84aa8dc310dc7ba90b3227e43140fc90750bf610dc7ba805b040a417c017820b212242cc896900f011a23c403e882721d6416c81f80690dc123c621b8f7504a223c289fc41b0842) (q (ReplayFast.packedGroup 6 0x39c732419982a605540cc521982a605540ca52178bca01142248404966b1f5c2814b2d96ba2cb40548b34a42b1c1c37946cb8ad61b2a8e9c04d23a5483e0548b3283b700ac0ed520d82ae054c026811c9fe718e47f952098c72190a902c5f50c3548062db8678a3fb20642d651f1a3e206ea8fac05900f147ce23484271fad47c643a918d03b547be23e8002847b159411e51ed87520f528f5c0a902c947a627c8b60a3cb152442187a6a0bf1fac82f51e18af21d0c09f84eea3bf1fac1cf855d2352449c38391cc85f70e9417d88bb87aa228645088baa3af04e409e8026a3a70b5c8cf51cd8cd2198c2e151c98e161c4c2e14db98ac2158c6dc45b98b7216bc38d51c58a9646b28e0c54b235a44842c351b98a9646b48908588a36f162c07591b5908a24328d9c5390a6a13ba11ec17d226e161a11cc23d068e08e28d6c387014205928d5c3bd079620127b9c421083e3dca850d09d1eca10b485051a9873e140a8d3c55d20bd468e1bd9090a33f17ac0e9519d8e7615dc3c051998fbe1cec3e651938e760c323ddc547101e1eea8c8c1e30639463e37484b8a3171f948c4c69f0792190a8c3d0d10f8946160fa827aa28f15648a35183842a235a8bfc4b5020945f61c99126a2f3085432c80a9047545d6343916f876e15ac3e351658cb2373a8acc45b02b1244e0838912a29b0e1c22586ff10be257483a42cb8bc60b2c33a51478fea449a88bc5b9236944562a987a6a1f342f413150c98af61ee2863c73d0f0143063c987911bc142f64348898a167145c3d350a388e2147c2c15091842a08ea83ac65d0aa61ea282fc39f224d414e2a987baa07f041c26250278fda1c3c28150258cfa1f1a0f6c1ed22ad405e3e9885ca02719ac33285c2a01f0eac3e24fe7870a1bfc3d247778f5a1af428f877712613f362ac839d0ae21f6c1e291270f02190c3338e5c92bf0e744af4fc18d0e1f1a7dec29705b93e8e390812706393dd60f483169e8f43cc3d34f45873a1fb42ac85029e871114235495f8ab2257a72ec6071cb93d0686a87c692bf1fc440b493583820b6a496c4110b85244e37a82dc9183041c16f48338d0e1eb2413c49911dd205e3369126901f256c45685828f5b257c3e3477790fe11c2365c3b70f8a435c0be45a98c8a11c22cec51f08e1111e054844689f71cac3e24485852a22aa223c3f30896111c2374465a04e11aa22ec44708d9112e1c0854d0152043c0b344479106216a222c88712b5110e4ac888308e110f60938721063510de05280c702fa3ef4420886686030f04180827a87f7110c489432791ea0acc40740cf807a23d488a91a4815b02b424480ce860b03f415142798c820dd212cc06b04f1076e8a6807c824b17dc02d8fdf239e0a541d6810b84c6225c40b40f580623f9c8d240af898224d2056c10b086e3dd4807805701ea428c018812500f6463448e80af015a410c86040ad841602b2057c0ad060a41d42fb820b218102b608584371eea403c02b80f5214600c4092807b104e43ac4148fed060a41d406780ad015e0b948e781db0b3a17dc19340af821610dc7ba900f00ae03d48518031024a01ec4138837015e0fec12c817723863e8c04480cc887317dc7e243fb815a424408584371eea403c02b80f5214600c4092807b104e43ac4148fed060a41d4067903f05d616a446181db064f430412886cb22c90b2e2de871a84b302bc07d8071028102b61e7909104b2042c21b8f75201e015c07a90a30062049403d8829106602bc0ad81691f46022405684630879096608584371eea403c02b80f5214600c4092807b10523fb40578259009a417c2ec8fc10379096608584371eea403c02b80f5214600c4092807b105624fc057830520ea096415282cb1f7e40fa165c2eb064d096608f80ae824b403c21b8f7501ca42cc09285992191049609290bd086e3dd480780e11f4602bc3bb8169008e042c07a90a30062015c7a38f4300fa20a489291a5218e06741ef83dd11820dd2092d00f086e3dd40708fa3015e1ddc0b4804701ca42cc7a38f430b2a06540ce83bd07be0dd407e811c821703d485180cf086e3dd4210848481eb02bc1829075086e3dd480780571e823d1408580f5217a112c86087b720be00bc12c82cb024a01ea165c0cf086e3dd407290b30b2a1b3c22242598b9a00bc2fb80571052209c7f690eb001606f47ef91cf052a0e04129825902bb22ac444823a81eb042c7d180af201e10dc7ba80f52182111c85980e5125a057207ac0f502163e8c05784371eea403c02b842f02d202f412287ac82bb3f3407ac30520ea10dc7ba900f00ae209c8c690eb123a03d486085f7085e0b2c8e7911702ba4242165d18d123a0c1483a84371eea06de2fb842f0c35042e057804f08020c1483a84371eea03d486085f7201e106c809882721d6015c8e7918d123a0574085909082bb0c1483a85f7015e013c175903f0c3603ec2e685c920be4564863410b860a41d421b8f75201e03d486085f7228e404a07ac0af0bbe013c8eb40afa02e409421b8f75059642441829075005a403c02b83fb0b3a168421c90b301ca01e441488271fda43ac0ef91cf04a2094c12c82e701ea0a4411680af036e417a07ad053019d02be21b8f75204a00b41829075201e015c07280791056453c4138837105220cc0d18f411e8a08b41228fa30112) (ReplayFast.packedGroup 6 0x4ec7ba5297a52e315a996c73d24954a0e941895ca52f09f494b52ad8c8a1b0294cc5671f814a5e94b8297066224d41bf92ad0dea4a643d2529785164a5a995c743265304fc18d53278aea0f143a69318a61f0f2c3ef92e090230a5c97488110f324c3a949c10725254c9602082d8a64724f4382406b8afe0f2c0355321917221da98fc29901f60b6298ec37f0f494c6e3a687d4a6331a743ea53178e1e4c563f591a8a1f31a1c87c53138a461f12973c88f09264b9a988c66d0fd64912946d28d0f854c3e14b881107821e6c0f7527b872a49ec16c530d81c23d8a985c6c304214c263eb873d0292140a983c6591be54c16322823aa4130b7c16e85e706c2482433a53038e22072416f52f1a3460dec44592f0a60312646f552ff87c2472411492b8a47312642a69238a59f4b3c9184259838e0b62035c06b04b24a6a59dc0a316754b8634e92e0a5fb0df491852fb89264be61f9846ea5ef492497ad0d702f510f6924843d02f54bce0d882dea5e322e41eb52ef835e4ada976c69f017d43a61d590e8a5d71e6c1128374a5d30e540e7871105b50bc60a790d911260bc445552e787e6221c2374de38ad6378a92ad25504bd43a64a8895d24c243a2972c73d259108de32b8215046d233e4678d36a5c7073c38882dea5c315ec3215103a206219a410c0eb1042223a18ac0db06294b7e14988aaa51b0d4c12a82fca4b34a3492c52dd876605f206cc55707164b640b140d381b2034a96dd07120760bac8435289818e0ecc94452d9a2160c7a96bd1a325ab223442d52d38e2a0b72968c1170232009a967d10107ad4b3686d83d6a5974a1461952ad92ba208c43b8bda919f031c660431581aa009a035c315119e01ac488425984b2233c0378188a41b0b7416d920d06e94a5e956837f07ae22e486f9296a59315ec3c0436f86d20d6c1b78f8aa58f31240968ba8a58b0da41ad82da81a7034c01352c381b2079413d52c185361bca40ac81500754afe51e85c2a57b2bac2e152bb8cae33ba274c73b09d14ae622c8592a56f0a6401352b5876643e2178c25d05e205e291ec3890aae48f493e52938dea0b823a5c74b25251bb63768754a5670e5c0a982972565024605d903501220622959c3c90f2e1d2c3a38f8ba20a3e2c1ba52ad874e4ab2958d10107b14abe109824ea55b0e9468752ab85360dd26f1c0c702f9322664492311bc54aa669c80c719854a9e2d985af0ea94a9693d82e0a1ef0dd488282250b850afe1ca82bf21ed4a8e0108146a54343b40de529f80c6244294ec09304554a6e2bf83cb0fa94a662a78c3ea52f0dfc629911518654a5635485c2a5271d1c2e15291a48e066a947d13105211a6e32e869aa51b1cf4186528b874a210a944c56902f94a1e33e86bca50b0dfc82988d712ba0d34941c82307ad4a061e18374a4ff04b42b4817aa1c3195424c90e1222b195488a527d8aae46b2458c8b10aae442c8d641ef8b8649e40f78318a4f70da412752798e6e1d042e1469b814a08ea34bc6970d36170a93bc575091510de1d9843690670ed44194e598f263962929c56f24a5481e36a92069c7f17dc71f51e586fe47928f8c03523e1442602f9108928b108c4a252758bd20ffa7e0c3b51f8143f62b090fc8c2b17cc30a52258b9248128fac5d72449458e01691f4926b0e5449a4fd3885e3f4a0a8c05b22c503e60a880f8843f069410f480d834a203222bc3ed08ad20d61f68834a4d30e1c8f552498ad649a227dc3b109f549161cc9248a4870e2c92251d58af6490a89cc03d2271417e2ae905e9fcf153c7f340af884a475201dc03b015d41d61c49074a08f013c823525f8afa497a07ec2c901f9451e1c99146a35315748d4521380e6484a2e9c0510ba50c4e1df87b906261e02939c3b721b243542b5926902f61c8409384eea4e3151c24a8588a3d715548f5526f8aaa0f5488091eaa4db2574935c82310ed49a61db87c492270e2c2ab885721be058c489831ea2af078c8ab44fb8ace13ea933c571078a1e02932c37b07a1498e2a891aca4c315ac86c90d502f60bbc3e252318aaa48c292fc3c701ba062292ec5630b0d496e8c99259900e44c292bc52f02e924ae09f892a89af135c0bd5255a1aa1f1c3e1852305e622aa929c4a7091614b42cd52518b0e493e43887c4a1fb13cc87e524d875620ca925c57f07961e02924c70f09d5491e34e80bea48b155c0b252438d4e1ce43da5241893203aa91fc165247b217c4ae87a6a477129c2cd523981d620f441f90d910fe16740be522fa45e122a91bc6a10b8548d62c0819aa46745140be523181460592917c06d206d48b61e4869f0f9d174639c85d092230f2c488522b80e610cc26e9212a453178c7f9484b86960d2442540fd81fa1baa7efc05b1fbd1ebe7f687ae8c2b171c30a522780ca452a912c2b70379488e10082dc8b3f167c0ef41f183e2077a910c2eb03c1052e034814a9033176440c521f8636040a90ec03d0bb23f42837c5d920dd23e6589810f161510c621888f8a26744cc3d352078f560f943ff44bd897a300240ac815240d1b4e36985db0ce9486e4f680a11459438e8768fd0903300f489c88cb10323f427f4c5d9007a3fa47e84e65883601da724c56b02f938fe2e386189c5b155c1c587a69c3b10b42e690e29c33387470c80e101c638b270cce1901ca392270ece1d1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c069822726a507b609d81eca3cf178c33951dd8aee1f528d5c5e70ce507be14b87110e1207ba87cc79b23b91a9635286ab0b85321609d8137004d0bd61d8856b24920bd40bd4c6b8f324aaa59ac04700920b7a361c3990e1e2cd2320cc8518d6028c677409381261902173cca323561e541cc90f90d86054c0cd82e7079644148f39168a5030f2c2bf87d509da2442173c2e706624a0296cc6d507c14a0662a8bdb23561b0c65190f90e1e46a43f58bc31b264a0462c51698aba469c72e8639017d443638787d7235143e61f182e6990b028464250c783163052361d16905cd146e373910d0e290b9e8638ca323560b9c8f3851a84b30e5c08c82588a3731548d5851b072e157438783e105ce1fac65190f90f2a4b6414b83c30d854cae8689256a5b32f6c9318d9325b23162979cfc118a54b668d582e70fd6431c940c793042a30546298c0306f6495c3439255116d495e1bd83d6a47319640529238a35746ac62b492d89161164496520d87864caa8d5cbdb2356498a904cab7004d46ae10a88d7186533166d78cc4a2db053c0638de30d96218c4338813112e0bcc12e50f98336431e1f482e6887b15ac1db90d921aa10f283ac3c5218d413e16c85eb05b90b9e173851b209e46a27bac3c306310b9e1738ca317864b2c62b42e785ce3052707c071028d32261e18f748f530a5c94042e78a360e5c0a982e70f2a46a43d483bf220a4b623d4c51b03162ea45ed828f24ae3162173cc5717b6498c3d4851b1912383c0c58ba918a6031c2bd82e69993031c6644e0f98ae146c0c587a91912498c37a8bdb042a41d46568215077e031c2af895107121bd47078c52999343e46f14c898f52146c0c58bdb1b5e4d2a466d1ab19911ea694b87a886ab21a41aa47a9a4c6146c0c58c5717b631645d48389042a36bc6f1886311161a6c61947778a2e1ea228dc51b171d149611d815d111e149444384708d870b6c90681c90c7a19d228dc19d029a23341cc916d27062f6c36187dd24c60e1c050821525e64dec14982971b2622ac3c9851b1c1646b442d888d212219646fa46c399464e0c5ed88cd073245b427585030c8a14a42a18c8919ee33bc24c80a30eee33f43dc92090c721b0c083867526e2072442d82db10820a5c07580ef018e01d464a806b04211dde0518776a70723341cc916d0fe613ac3228bdb24c632261c380a1042a32249c0d2d504754dfe0ea8318a6fb18941085255876a224c92a42e78766053c1df838d0f220e2410a855f0f72222433e823704c606c444a82e705b523364668b8ea51b0eac1eb48cd833a315c5ed928d071a45b493180a1042a233414b937a83b307640eb9016a51b4a3462b52f3870e2154444815f25e608d29bdc38705b60b740d8810726f94a365ed838d029a45b43c8838b24c6028410a927d10aa216c446823503620b6c1498361052e22ac6c987e726f521e61d690d510f24a3445548cd842a02841c3814d0f2249f442a885b111a08d446681b11b1e0b6c1d692dea6fb36fc0af537b829a1e441c592630142085493e885510b6223411a81b105b60a4c45592e11b254bce08392f2a6f3189c3c65357a1e60c7a994c297265145b6827916ca673118489c516da6722e3a83ac38920ea45b434d5339a4c61bd47e48c56a66718343a8526399462f0a6c9c3ad076a364a2afc3b321b2224c0be82630abe4ce2644c38724c6322296cc7dd26e6432294bc3bf25c1383e32b87a2998b383c9998cc4a35733f464a934319ed3f2696c927c9b7f4b5411a4db790be4d5a074c0a101d136be1d983b5198d346e1df87e725c1328e13e9297072a4de42ae937b07c219b48d481530f2a328c19e8d1b23563f241ca82c1049a05d268dc2890335328e94b839526f24dec0e08289126a0b7c96281af06c20a5c14c811918aa15741f0866d0c8a46a43eb8ca3033619141268c5317b630cc62c8499249a159c9aa831526fa3122651cdaf1a3636946dd8d771b7e153424c83ad0d0e1ddc65187ad012e159c6db9355062a4df68ac91d6a6f74a5c827c70f18a917fe94f82110bfe413a9bcc2890339135e257856909ad1dde24c83b50d0e1dda9b9c6a126e54dde06080ea9cbb492c72e80bea6974d2c5ed4ca39a3636fc65190d71b7524ce24c8687126622f2305c60b0d5d4dd62bd86430f021a843a553738d4e472297bc721024e4bda9b8c0a302c14dbe0598158a6db0e2c918536b871643d29b4c4b30e6a1c249605367a0264ae42e153658d5a09ea9b1c0bf25361d9c40352f5876e15ac97a916ea6c30a6c3a8535f8c8a24ca9aec297062d4d6e1f9909ea53f019494f535987e6426a91fc38b0aae48fa9abc95d0f514d5618a8ebaa4af4d0c629504f8c021f52173c29310250b36173904e857f0e5415f8245059a495a9a9c3750a7a05629a8c11d05b14c369868f92a69f0ed486b8ba8a69b18043a85345a68a343a9a5cc531752435c62c458d89721502074d2430b1a03a29a4c57b23aa48dc32153478ad20edc27d812d25e94d166c78ca11b264d0e1d990d6a6830b141ba533f862a0a641ba504f875a0bb4129904ea67b073416f533b872a073408c82d8a67319f4321532f816a4cba98fd31f266f01940a35297a52e0a2460a533586321c843e45333a1ae3822998c017028d4cbe1ca816901664adc16c50d78d0e378c86b916e9eeb) (ReplayFast.packedGroup 6 0x36bc06392391be9098e1cf83b90f2a054c8d48283234e19142f186750c7a0dd414986cb0eee024466a8c9d04c6340a3bbcbdb0f2636bc43384990eee21a663a821517851dde64a87771965219e677826319591dde1c082150a9a029429246cb8f26024467b8d37119e358c6608381042a36bc724814f06a91476863815e84bb057c863825d03350cd61e081e3076e15ac8ab92f706310976144825d198a0a0c69d425d850623343c8838904ba2f6c9a78c58855b14743d3425d9c1634dc4678cc1076e378c3658215029e1c848b6934507720cd412e4263842a31d2085c657042a0e243c8814f0216098c44a88991116437c434823702fa0ab43bb425d90c6219c409889705264dfc12e48a19142195495d48a19be233da17ec295074a488c45082fca74f0e743838502a74b436c91153a3873a0dd29d0c33706310bfe19282fe85cf0e0c17352af83624aba173c2e724854e7e011801f01bd39761e5879702aa441472e9126a5e74bcc18e4e5d8cce39729cec3ad09094e6e2bd85c30e961a9c3ea518587164612378c6f1096a0a8a9c8c29f063122a629488a8896f12dc379538b8eca4e2a17dc29505f54e2e3b886f285f70c9417d537d9b0e363c88a8d90a59f0df4967489d852a0c9444e537ba486442c7f3535787ae440492152f381824bca99ac47f1d75057e0ce828902bd0b9e08782e6a63716bc35752f383aa0982132c265116d35a60488c9d121635a28f5d0d921aa39248b780c123d54aae1928d8e92170eac2b590dd07ae030445b90d921aa05ec924916f024e1c8433e890aa3d719f413d415f82be0672806c23120191d4637387509f6f222c982415f8506057a6c9c70d089933261e2931a98eb0ecc66446418c06170a0afc15f03290aa63ec924682bf057c0ce423585620aa47db823484ef0e04955415f978609dc0af87dd248e02443208d9318ea358c68192f31aae0e1c848d09125aa47aa6c9cbdb171e08541c0864118a630cc32c938123d5057e0af8bc286a71b9c2dc875082bf0a3c5c7835317b6364c0488bf118b2085405083870f26314c0af868712c61f1c28b91ad10aa49546014d939b26343c1d88d3c86a70d4c62c83b517b50d4e19a80a1070e05341de809106a6358c6b48d030d0e1e4c10a92f304760574444888f0526435444990cb04be46b40ea851726694bce32c8d5686a7316419a835317b53dfe0f5821086a71e4c0508387029a024410a815f12c60d4c8d6851725e50d4e42a885b115622341a98235055602f408f8f7e82bf0e1c0a688571116204c0af82ab04694d2e0f1890aa6630f1439e87e30f014b961e292e4a5970f1439e87e325914ace3ef932ca52b08546874ca38716328a13bd295033909ce1398290812709dc0495295a52a315a955c85510b622ac4468352a52b0a3c9a5435386a60a9c11a527f8fce491a931c8b312ba1e8a133c7e725d901fe133807e84cb4364724426184ca0d3413048bb9fce30fa17fc8bb05fd43d687a9049056e0c7a921c3830aa2043c0b15223874a0f528c2d36d221644528a4c3af24fd43fe1ea86f526ad36de42b81629947215c86f90f5056a0c7a44ec3d121fe0aea355c5dd0e2d17fe9ab83d085cf227415e42c58aae0e2c6db924283cf008c00c80b881a71f649764091a4c60e643ca82e726f64e440a9819b078e44140488297066232248ab837504b204dc113802681234e649c8815324c60e643ca82e726f6066c1e391050aba4acc04881750232045c06985ff06d2079c40286ad078e45220f3d39124c60e642ae809102ea17fc16282c105360da4173879502a64dec0cd83c7220a045c08c80d303ce0f848c2863904e2497c3558ca31fee01949be5185a722498c1cc855d012205d42ff836905ce1e540a9937b03360f1c88281170232034c8a4d2c31947456401345ff85ce498c3ca939102a60e649bd819b078e44142ae809102ea045c08c80d325664e641ba82270bfe201448891d71c1d17fe173937b03360f1c9c8815324c60e642ae81e707c2328c959833d271502469318399272215740f392b32732054c3ca82e726f6066c65181690bfe20148a483690afe0f1c06e830d0d5a461459a8090a293488c17045ffa4c60e649c881e702d20cf498182e726f6066c1e382dd06d21e540a9910505322cd406992cb05bd079e95993992722054c93183990f2a0b9c9bd819b078e44142ae8ca30e1e1c2c38987ab100a15fc0f3817505a20b2408c811723a63e2c8a485ff2555079e0a983990f2a0f1c882870b0e261574998836903cd1a8e351929483cf0f1c1cc80dd0d5a079c13d5331878e0dd47c5822704d609a494d89110e92426684c933101754ace14282e68d53054c3ca8399078e0a5c87c91050e26472495986a925354e6665182e724c64dec9c8819b050a054c1cc8795078e44148d491a70aba1c2c389939781ba497c2be86a50cea18ec2458e57272b1024255539386f608ea9c8d37b03394e3e7fd8f9701c23d9a9c6c2dd009a0b6a84cc01b002602ea3a9c75321314e2e87c92ff85b6072433a41e783ce4bfa9c4c56b076e05ea930c3b724c139261db8e48a70f4404932444588de111482953858cae3d2a6f8c65d1be1498e62b937b24c54b2e14d81f30d4a09ea931d263259630529c1c0bb02e9230637a88c0a6f70a0c173534b98a62f0c4588b8ea557)) (q (ReplayFast.packedGroup 6 0x367e3b982e08b1b0db414d858c9b23363c06a819a9b1f0e5c97782dd05b606a49684d8d82a620046c3855d231e0f826c3c153100240bc2ae8540849706a41254d77870e0e2c5e44d69891e2daa6b3c4050032170a6b2c5af2401358e2a4854716d9037e00a801301bd358624b8d9a9abb0e5416e4d57872a43da645c5490a9615146454d4990ae49a2376c9090c1a138c3764d3d8bca3fc269dc46919cd34e689b817a99e31e5c14b8cf09a6f15842c34d2780c2488268fc155072a441411f81cd267d343e1ca804b009e4a92681cc4d09e6310a67ec1a903e63f2c9ae4cfb874e330a271c4e312110c2618487e719f316040ce4cf786f60dfc5234cef8a924c7266fc49d1b9d33561cb8153220a4adc1ba4cc7915a1622662d0f307b12dc68f48b7099870dfc941931c9983125c8db45bd872e054c2de929d18d532b66d984f91b3d32861d9823c993b127424b8d1e98eb15242a385451bcd2ea60ba80270a560412184c3090fce48d244bcc4d09ee30a23a3c8ad0b150c2614583090fb21f7c5928c37178e4a1463046ef893a125c60f4309872e1e5c0a983cb220a1a7494d87d90fbe1bbc14b874706ea225c92f8227061232141cb8119209e4b4a269c56109a51bbe34e929b0e420e5c3cb8153079644143ec87e7112e497c63a84ed00361bbc88e8ba898eb497c34e929b002e004c2768146912f1f643f388968037006c9514ba9824e30448eb90fd1825225e5dc8bd118362c5c8c18c0e8ddf2ee460d9053181d0e46934910124ad0c4e0548659212109760aa88970311057e2f1867482172c84078c6ef01e209741df92c904ba057c0a991a72352178c3cb839f077e4414373857b062503c6078913104b903c6078819b27320a241c880f118ea19f4954810a92174e7c2e1410b9c0e359467c8cc31a7238341d9810a912f0c3c1ba482781c23e7a0a5cc9502950e461c886ef81e2066a1c8c0f102be054c12e8391077e0a24141919d2732242c377857b0f7219f444b81451f864b1c413929519bd225e5d480c717b5209e6508d8d1a1e4ad494446ef877e1e5c64a857b0f721e04049902884f3008414e827888930cf498142ff8796054c3cb839f220a45a2124c3cb265a46740a340f198aa0974662827d017e03c4104824909122442124c25d07964cb49cc815f0f2e054c1cd910522d2327492580bf0cfa1c84093817f061e0dd412482430892209c3778cc10caa349c6d28d57074e0dfc17f48279aee364444c8d86889311246c746ef9ace34ec6de83a706f20bfa224cdbb1c120dfc65640f184ba03c44888489017d03c612e8cc504fa4cb4035924b07964e643cb815f02a60e6c882830f06ea4bac11f80f1042218942e840f184ba492c662827d017e0f2c0af839b02a64e641878797049205fc996806b233a44148b48c9d0cfa083494f9227266e005c04280f118ae314c2248827070a0dfc6a444499b0e44ac6ab40f1912e112422780f0861f0c3c3774cc584ba32749474cc19eee3e94070901099674c347f74897912e3fba078d06920f6423c80d80f1211932b66dd8d63074a0bfa64ec18b02bd3256010801d01bd31d6864825c926719bc38684ea92174b9412e46ef82021bbc15148a18bc61c7213bc37f064a3f9c8798952846b184c3c54167829a09dc11a8166912f3e4c0719086855f0ed46f142a7855e204a117c381045e0acc1539262912b010400e812090fb1d0c0a142e7852a0b9a12ec25d18a921a61bc82bc90cf03043bb425d98b2057c434886704ba46a48d3870d0e0e09f4499839f0aba1e540a983c7220a4e5a434c89510ce0974048886904fa0eac8b883d71172437c44b887d064a300a434c25d079e066c12e809110ce09f48b88c5307b222e486f886910fb359c66a86570f4e153c6ae486982ee219c12e889518a6242c048827d22e20f6445e88411172437c45b90d504a20eac3c9867726fa0a54450909320ee3d241048201041621a44558f7720c2430c017805b0b9a3f7c43d887d21d63fb48c089170016186c10b822f093e034407548a191424c1c67d490b84fa09c40fa81f9212a423c359867721252256433825d02be225413e890b12670f3c0cd490ba34e46a4383870d0782054c3ca839f220a15749cb489590ce078c19b825d0122242c6b3837f251a35a445b925f21aa04fc6b085671129242e12e886718a6078c1bc890b18ae0de419b8ba904fa0eac1eb88b921be22dc86a8bc30cae42cc44a48cd827e497a44ac3c103c60eac80787c70e4219f48c8807f02fe09ea434c5fb0bfa1f0a433c25d02be21a443388cd0122225c8d38645112a2fc2466c8cd17b5233e1268290919b09740af886718a60f6445e881f116e43548d386450d0e4a6435e849f093237ac2048dc891330dfc4134897a556358a43cd0d50f264c4c43c486984ba057c43383cf012221a244ac3ab06f20f5c5ed8933186521a68d487070e1a0e7c8d3855d0f2a0cdc0a98291048e090c1268667033605d41e1910506ea0a7409080410b8618847bf486784ba02446298c5706fe4a3445c90df222a355c1bf928d1172437c45d46cb86fe1e9a28ec7350e7e404a131c60d1fb9097612e828f1829097612e851d0336057c144828304c61b2a3bbd39524ed1b2e62c86cb17b621a45d446cb8122358c6c782950d95098e141826319fa382c69e8cc71bfa) (ReplayFast.packedGroup 6 0x15942b08cbe81b7160406d83f88ecb031c65046eda216414a29cc0c725b9143667f936d18dd114629e848a882b01c420c440d8c22170a16ad27708310b1e3768b1883df1c440f742bf9a1e10020f7c1cf0bdd07462e1822526cd036e14586d50afa036c2c082bf0d9a1b6436e848b0a720fa428681d103de1d943b892c1058e497c26f850e858f15f4245845b08b21eec125821121ca07242e184151b1907be06d86cd057e160436c86dd0a1a07443f583e9061210343848711058e067492f8071078e1c44384857d0916116c22c852d072e092c49681ef25a242640ba42c78afa122c22d84590a7a14e40aa87bb0456092c10890e50b860b5c16382d5082a347c1ba440d90c231d42be848b08b611643c4872104ea183475d925f06c20d5c1d188970f764e3412581c90176170c9b4840d19e633ec1bf83d7116e435422885630f89114659486ef1f6a375427c8dfa881b10345b88daf090d103685490a721363e5c7fd8f6720da109c88441d18afa0fa4245845b08b214e4205840d1aea11443b28771258234940d485c303a236366c7819c9aeb1edc69287090e22170c00c84069a4b468416f81191b1d143606d857d07d21b3436e848b08b214b436c82bf061216044008d690e261c2c692824b239224b4205850c9a4b036c36682bf0db21b742c0830907d234940ce4d6987320f82692c57d0916116c22c853d0a5a05541cb83e910020f84389870b1a4a35a492f83c704ea01c488292d1125a05d490980b1213135a61cb87bb0422439416b93829a4b11442058dbd080d347e01381810209331e66389649a2b493c2c44ce59e822402660c587224613525b0c563201d225e1b0835705b51eee081892b242512962b183ab06f63eca15fc3e7057e33e2167c56307563eca15fc33d072e0c8c2be80db06120a942c0818b100215741f087130e160b441678175012e1b3436c86dd091631ec22c845b233607d405d8019005236f4025892d0816183444b82850662383c3dd8cc116c2129415f90a6998333046724cfd8a8e33a62a28c2e99cb3d9c7b78f5f04b63272660c0e5183232b62c58ed307b131ee01080170175036e36680da913f15741f047a98756396215fcf67084e426a120c1550f5105ce19e880081b709043fc8581033605fc0c280db01aa055412087f902e6160415f819d0daa0e546d292ef18f6227c16c4c7b8352091414c42bf8daa1fe41ca8773033a369415f92ef05c2227e8048117200e168a120c173051a0902161c5630b1109062c0819b02e6160418488010cda40bc1ca815501b6061468f9105033a227c12082c3265d2ea62a385451a492dd613a878896df0dfc94646ed89f22c72243cb6f091e2d9214cc39725a24bbc5d4417382e61bb419e88610c521fe42c0819b02fe036c06a80dd033a121c14c8b75206a040c8724b7582060e5c872821125de06a416b8ba88533067414c81c702322cd40294b71893a125c6cd8dd11a2a33a42b18fba96cf151c2a28b6685870e643ca81530aba0dd416183e08ddb0c242c086ed0db20a3c1428801205e16040ce83990b02054c0cd80db030a441444f903504b2439414b8102913f0e640ce819b0aba0354968817490c3060c1ff880b0bd20b7a376c58102e60c2419c8331100240bc36c86dd03ea08041cc83230b02145406082a5243206740cd817f0aba035406d8185220a4b440ba8097206a1bb401487bb195a2dc41ec88bd108203ac2dec4970b791eee3dd906d000642ac81990a7232a173495047bb894a33042dec49d1b9912966b48b6087e3158c3dd4173851605ca14cc19b01b636420b9c2850daa0a3c31584a5061201b4205840905320cf43f583f108661dc40b9810321ca16046c841738ee21d94278833d052e05cc0d581f3258a0b6c16f85ef25720d5c1bb8397020e170c18d8c8b2716049c25685bd1b72161c480890311ce215c26a816318f516f62de856307563eea2dec5bd069a0e9c6668b491a5a235c6a145bd87ae3eec45c856110ae37bc5ba9371191d05ce18c831d078605ca1f8c4510812102c1f8833d00da1604430819d033603540c285bd090e040c3ac90e504221e24977915f0dea0b5c08284ad19ca33cc67d854919ea227a67dcc1109e6304a67ac3ab198533ce62284f3189d227e44f83a51985339663a8ce50ac6161c4808903121a435404390df1046130c6ba83ab263a495c67a4ce599e636e46e28ce50b0e0e2488f87a499e7227c1d28cc318c9227e6cc8cfb1a25121e0cd8185033a0cf414b831b04b21d6c6c842998b02466c252862b08a20fc41478309081201b42438483050a1b542c08801073206740cd8d8d1b0e157406a8185002e0a6408b84ad07c21bd444f82d919fa378c2a28c4718020ec46d68967104636cc92b8cf29bc7340c6f185630b0e240448190d5010e130c6d68c009bc7340c62384c3010e240c2c3856118a1227e68183230662227c2a28c47180236b44b3882307b236ca6d6c4fb1bf1227e44f85630b0e2404481890d21aa021c41184c307b235d66d684fb1ae9227e6f185870ac236e46fd83d90986227c45f4de392062434043882309860f646da4d919b220672640c54b0a8e15146404d0f80a2343a65dccb509e632ea6e4c38724dd36f600c8dbb873247241f04daf8ac649426d2c119016a0734029927b0ee6343a2c6c2990b19))) (q (q (ReplayFast.packedGroup 6 0x410c48e918d1c112de62138ee712931834452441f840600b47148ecf00b63a641028eed232a2204875918d122e107c4a4841b084e060c7734949a44a3bd48e991d91cfd107e102802d1dda3b3c74c919521d6245c2fb82031c52091c20f8eef085a25222e9c5cb084e186a20fc205005a3bb47678e99232a21ec89282031c52091c1228eef1c8e076c7738e0b0b8e3b3c74c919521d6245c2fb861916f21acc77841db8056171c8f9402d840a00b420f81db1db2016c8e8887b110246346fd8f0707d600c403e807908423c5c46c82a51c1a174c2fe81a3233e074c79c85c50bce1b8c79a88c90c6611ec79b4e0d8092392c070847d1cd537ee1028ed923a222048c68e650ba7081476c805b048a392c015807901c2039c735847d1e2d076e016836d06ce0c5c6fd8e0d1bfa076c74a8edb05de1acc60241db9c1a37f42fa841f00b6474444090eb231a245c6fc88d9054a076c7048f0883b737f42e982451c9a00ac0ed8079085a038478c847d1cd9383620f86b10516383430f842d084e393c7328eff0dba3c4a732ce650ba5393e76a91731da1383648b891b123a43ac49f918d23a23a5402c82ef0652382415285d31da137ee016841f06da0d9c18b8dfb0516383476e86cd1dc9383672785f500b6474447990eb084e245c30b85c51c1a399615288d89c1b1e6c3cc81a90ba6170c3048f0a9bf7393c6fe8e0d0b8e37ec76d4e0d8bea185c48b90eb1cca10b48e88e0d1db93996732805b060d399674a82ef1809393e2fa86b11bfa37ec76d8e951dba171c35c80591c1a186c48e918d1c122de2706c42716f137f63cd87951bf937ee02d8ffd21d6245c440918d0bea23641528dfb060e01f40ed91af0b8a00a40e98247048a39326fdc05b1ffa22048c68e09083610b45bc81831e152de630488a516f1107e10282031c66389c711841f1bf6381c3048e369bf74654875891700c217dc10188f30c2e106c2e58dfa9c0f1e6c3ca86b10d6638d46fec2472355107e8ca90eb122e17dc101879b0f3206a44528e2b0b96214c30b841f1c5e170c2f38e350d6611ec71b402d840a0db41b3831704061e643cb802d1c66389c7118e3b0bee252c30690eb114a1d6448b8e2b09ba3f14718402d8f3614f43cc83730a6e14bc3cb81a9005a3b6474a8ee100b2183413188a50eb217ac76884dd1dbe382476b8e07105100b602d8dfd0be2183479d8ea712962204875918d122e3824786802d1c17106c0c14e09884e465a6fec05b0f361e643cb81a9114a170c2e285eb1bfa3824706875909ba382a706d2211d4d382e2fb805b2442186c74d8ea51d3e381c48c4e099bfa1e643cb8f3b1e0e3ce43ac803100fa13744148f251c0f44940574dfd8f321e5c6fe8f3b1e0e1d6421284dd1e4937f63cc8797085e109c7868f0511f713743ac402d83b601f447d8e4f005a3d4c12291d31d1937ee0c18e2a9bf3171c35986169beb0bb417c8e989b7336e4782841f1e2936e621184291dfd2de623d8efe96d31834276875891870c6446948a58f361e640d485ed0b85228e1c98db8905f236c42f9268902b125432a8d0e8ed71dac5bc865d16d11dae32c865716d9175625d85d50e09167e15a881489fb17dc2cf44358d0e3962202c4a1018e1012218c3a90aca3eca20ec3890cae343a202c5650a9248ca103c3990ab2409a0ffc4030eba1da43b1841b0c523994202841d0862081c0ff907120d641e48399045097600f447a83fb10e613348a784fd0b0212aa218c7630ed2399420e843103f241cc2128f60886307e4835441d8ec61d742018e6508361074852820d040a3d94826802f04ea0c9c1759030883b106c13a8431040a1072218c7630ed21d742018e65086210941068f78883b1d8c3b4875d0806399421884bb084a10d4159841d041a3d6221ac763041a3d72218c41b213e42fc1068f71006209d481e82eb064e10c2202c48d041a1012218c20520b9107617583291146107487588c2883b2294451893921d637d20a5c17f029510162028f651ee210747b64405880a10ac212909c880b427c21090ac8807101420d882f0ed61d743b190970ed242343128403009e01440258045203641247b184b710ea463413a8dfd22c640b2201c20d1ec610ac8438403086211f47c98dfd21263fbc015805700f220a47f681bb1bf110163b1876b105e18943ae84351bf610126fec0751f2632cc073847d210d37ee84b804f00a20b7c80d9049056e2fa26fcc2052091232e017807a905f1d8c3b5907b0ed242343ae9097041a3d8c05788cb105e00c46fc81f923f241a26fcc76b0ec641ec3b4908d084a08347b14df58e0a169482d493d927a06f26f8c3ab0ace37ae8c38b6e9bcf215c9b54cc78ac6331c8074dcb9b962d7c2478b689b97127424b8dca9bc730d45e280a9172137566208c5309f2309a68ac5631a29373624d84a116b937161c984ea9b7b1fb48d44db98fea140a6d6c55b02e936961ca81c12549099613283d89b370dfc32b8f4724ad36663f7917c9ad31c3c6b44d918d7a363640f89068f9f0f243e74d75876a36ba692c55526e1347e1e392c29a271dcc9034933873a24ca25bc03923e90a8615084b680d301a47e548f78c4223da687c5492265341e60684f9182133961d88d069943158c6728586882b137c20a4b7187560e9c1d28d1290c30e1c0b243f98ac6) (ReplayFast.packedGroup 6 0x12847bbc3b508693dce2b188fa8f731f743dc4f6f8fde4912313c7f90c4e1e2a7b3d2df06e93d8640d87a69ebf15747aec12102e93d661d88e589e930ea492b4ef1874e0f5a6c8cd910b153b4e7b990a09cdb195435e4313870e0c4a732d10302f939861bf91149c9f0dfc7dd4e4d864a0de49d291489c8f0cdc8c84dcd8fae4b9226bc12d09ad372e6e584951b99388644189069c1f3b4c1ea4e0d86124b82705cd491205381e1e78cf89bfb0f2c8ce4dfb8e1e1fbc8d44df7a5b246a26cbc66d20bd36561f98f809b170e7433684ea902f0e7440b4d8986ae4b82688c7f30cda45f2685c39f02e92da61c68b6899c3445432a8959110611ba421c38510863f9a5bcd10102c52da614b832f05b92d361dc831692930ed4650493d9206437c7f348fd892e3eca47dc4970b1120de24c8f98819b20dc06647478e8e256a376c6ed24d123ce22e936c9027240c2c541a7834a069c409440587661012462c5571e8638b2452c51f0b111176051845c9147220c23547b787560f5206cc6f5020e03622dbc5af0b6e19d2398c169008a1cc405b413582d204d4398c021023917562eb803d127a175203dc05701ca10b403d46cf80b21b6a30cc5cd0c311b2669e859102e919061c486570a921e9a305c5e307fd17b631c931b0ce117ae2ac88a2805b165c01645e1892e37da2e9c6b90d6a3cda102c6dd040916968d291111f89167e3bf87fe88d30fa43ff440d84023bc2183c6dd10050b5e3678200805b1dfc01642458e4a2322102c7950f2e0f9c2cc880284031e6c3cb82710c1507ce1f488028397137c89f41c78f321e5c30688fa805707cc01541c580b238220c1cc2b183e19745dd41518f361e64206402b840200aa01dc7990f2e1db401d414b8f321e5c99940519c5e10a4718403b8c1a13743a7402d87ce40ba015c36706da00b40a8814b05ae081476c830700760c6479d81c500a200ac2d2859f1d0900ae79d91d1110246341228e4b0056060c20d91f8838b00ec79d82ed0f361e643cb81a91e0e071c14581c5048e091413e85c31e6a392c30484691a163cdc6c586871b11071e79d87990f2a169474288c50b3e3ce40e381cb0e39169607d91d30f12137c707459f918a236479c82a5233d00ee29b803b035214bc3cd853d06e6098a20fd1c31c9500ee2d785eb039617b40e48f071e72016c3cc879704ea13b420d875905ca00ec8e785a50b3e107a01dc87b224a00ec20fd0391d090c1e10282d702960544016879b0f321e5c0d48307114a3c1c1f585c30b8a179c2f581c51e6a3ce420f84ed0e9d107e76c81a306ce1e541b683191e7617f417691d10dc61b246cb8ce10c9a16b2183c60d0296081476c82d702a200b429e853706ce0db418c8f3b05da0c1c1428f3d0dba1b3478b8f371a222d3412d80e71cd6392c0bf922e860f37f479a87950f2e36546cb865719c23cf414487fe85af052c10182051c65076e3cd87990c81052e0a8802d04060d9c1b687b703b6389c71585f70b960c1c02f8e1f083e0c6471d82ed0296185c70384891c6d052e1018e3b0bee1e643ca891721d625040ee82510296133426f87311c621b8c0898e391c4217ac16b441f84061e6c29e83730a6e14bc0d4827504c6106c23e85e7222638bc2308e34860f080c2fb87990f2e0c1c48b90eb1ffa473c71d82e516d10c1e10180710b9617dc21c8e3109be107c71d83070c2e106c70388fd1c6d107e13a841b0c35076e3db8151005a06a40ed8ed100b617dc20f91d121d6245c2e9842d1dfe11ec7858df91e121b5c6fe45d38bee23cc8d786b11bfa3c2220fc7990f2e3c342e984ed0c1a09d42e2875908360b940f041db8b96109c0ed91251232187c30d85b10d6217cc6fe8edd1db611ec35c8ed483b700b40a881db1292109c2e5841f231a247430d85b10b4a3b7c5bc859f1cf5107e0a881db084e107c2f08edf007639ea20fc5cb0062109c016815103b625240d4804d01f62de402d841f03c20b9409081c90f3614f41b985370a5e383c13184df1e592de607d804d0f3614f41b985370a5e06a47708263039204824a4c4270b960d9c1b687210bea0c6430d8919122e449487591d11dbe01c4057803b1dae39ec26f914a83b7109c2e580310f361e643ca85eb129217d430d8919122e247489290eb231a474438e81c7038219e476d81db00fa391402b90351cbd25262f584270b961e6c29e879906e614dc29781a90b86098c2f8861b123a46344a442d785ae1c724a4cee10bc3016c70445d38f3614f41b985370a5e098c786441f885e47e20a8c02d04060d9c1b681a91c523b3c02d85d31dce229420f86030c120c647768ef116f222943048ef10c063bb42f8805b02a222943018eed1c16178247fc02b01ce01ea2f0ce3f1dde37f436a8efc8ba71e6c3cc81a90ba63bb42f086408ba73b3c0d4802d040638a402d841f1df217f41b683670632109c2e986091de2252447f8b798d621acc6fe8eee9293016c0a8c91721d6077c0a8825111a639822e9c5cb0bfa080c714803107d6016c0d1879b0f321e5c0d485c30bce17ac7778ef50ba61b8c48c89171192449487586331cd2077c7788ee904a21b3c357441f8f3614f43cc83730a6e14bc3cb827509da1834131841b0eb21d3c2e2862505ca0784776402d840608140168e291d9e3bb402d85f7083e3be45bc89491dce)) (q (ReplayFast.packedGroup 6 0x14401d80fb1c76389470f8e270bea173402f81f081f703ec2e6802f03d2245c0e390eb1fbe3b520f4c5b10c3617d477041c7922e2474875918d1fbe01ec72f40fb80563ac47628ec71fbe3f8c912403b80563afc78b8ed91e7639ac2fe805f1c66039401d405180a23c5c792842b015f082471940518412011e028842d085e3c5201dd107119500e601d8f57015e1e6c3cc836706da011c79980fb00723cf43018fdb0bbe3ab40fe85c31dca0c8417c89b4807302bc0e380391e4610b40ff4039815e011c79980fb00563b2c2e681e91d1e00e47f6891900763d5c23d8f510bea00ac76585cd0f361e5430b8df90d6225347a541e9901603ea0e3c02b1d96173407d80471e6600ec7ab80af038e3ab40f4803910163a3a0f4c86d1fda43ac48c9195244a3b947aa81ab039717a40a8403980563b2c01c87990f2a06f425b82a51eaa1de48b341c7808e3ccc07d803b1eae02bc0158ecb082a137c2d7890f208e3d54747922522aa12da07dc0471e6600ec7ab80af1e2603ec1938e3d038e082c79e81e903963ab20f4c1c50bea00ac76585d92379071e79183271c7a03ec0e38e5300763d5c05781f51dca17f41058f3d01f63c4c0238f330f2a07a42308f4b049a359420a88531d5907a60158ecb0bb200f43ca88191b9e43c411686b10cae19dc7a541c79e463c4c073846316b903ee78980af03d23cf421381fe808f00ec7ab853706ce0db429d84f1038e3c4c0238ead09de133c9098ee506420be46be8423084a3cf41fd8e3c808f071c789803b1eae02bc0238f3d01f610941078e3c81f700ec7ab81c7008e3cf4301879b0f3209c478985dd1eaa12ec3128dd2808f00ac7658f13007a02bc3cc87950bea108c2d281131f8a3d54747891905a203ec3d78047114234ea0e3c4f100763d5c0158ecb0a6e14ec0f48f3d0b9a07ec902891721d6071c75684ef232a484c77241c7807607a40fd80af00e20c9c71e81c700563b2c7ab8f3d0b9a481448c8fed005e06f4152891d231a245c87585f509e202bc02d8fd3239e3a3c17290ef009e1c6489d878303160d02193c209015d07ee01d8f5703d23cf42fa80af085e10a471e8f2308f6485c23e8f511e9639c46fc81fb122e3b94875825b00be077a0f4c20b015d00ee057832303d23cf4201803b185109c64df85c2807702bc0f48f3d00763ccc306879b0f3209c471e84251e26177c6b34271815e07a41078f3c83d302bc0f481ff841238f20f4c0af00763ccc13a8ead00563b2c017842f00b201f48c6891d0b9a16c40e3c1f51dc902be0158ecb1dfa213471e81e9015e07fc79e85cd064e071c13a8f331d5a10bc02c86cf24424634772891d202a186c2f982711ea10c9e19381ff00562134108432783fe3d5c193878b015e18449098103082a141c141925f03350c9e0ff8f3d015e213471e83270c0206ac195815102063ccc2f18271050a10bc7a58f510d66375a300c02b04210cae0d5832703fe3cf4057884d1c7a3bf43088151082a17a47568f1305de109c6c0432783fe3cf40578efd00563b2c4268e3d06be0db47aa82db056635446a3842f05de084479990351d5907fe77e802b1d96213471e835f06da0c9c79981ff1eae0cac7aa82db0f0e0acc3718a7111b217547728f130bbe0542195c5dd03b607fc7ab884d1c7a3bf41938f33015e00ac76581ab1dca0bb446c8a7b0562109474790ef1e2507fe0578efd00563b2c3cd879906be0db430090450c4a1d740ff85c31eaa0b6c1598a66864f02bc1938f570ed24112193cefd00563b2c4268e3d005e1e6c1b6853b064e1dd47aa88f510da43ac8e88ee5035623da193cefd0d5602bc015835f06da1c5416d8d4705da0bbc7728ead0c0a1052057c84d1c7a02bc79e8881035605440158ecb1dfa00bc17283271eaa17a478984272426133430883670f2a1e5c1b68a4f1d5a0c6c36784dd0e8620ac7998ddf1bba24fc8a7832b20221402527c275082a3e9a057c8810356054430881e91dfa00ac765884d1c7a00bc1b3836d0bba177c7aa8f1311ea21d48a080af1e6610ec20a831a91030d9c1b6831904ea0c5a0f4c36706da22040f48071062d07a60f4888180e6015400f8efd0f3614f41b985370a5e3b944408f5700e2071c0a582631d5a3ccc312878d0bd20bac79e89451e2522060388efd00563b2c4268e3d005e3b9402a8ffd11024634176807908263ab4772805500563b2c01781a106e214dc1b3806d1ce206240728f2308f63d4413d825b149e325c686812b01861f4a38ac7990f2a1c52355c02b1d961e643ca82a505663d543ba86aa8e2b177438a504d85da351a822c7990f2e4d3281ac6110829213681a820d1e7a019c4268f330846472c789484d80ce083479e81f71dca3bf40158ecb06ce0db48fb8e8f1f8e21b4875894b1d5a3f3c00b884d09be0c640a35035a06a41141068f3ca08b00ac76585cd1dfa40f47478fc71fda410e48c85b0a07b019c8fb503583ee3b9269dcf131e9600ac765837106be394c12782331a7540ce43b90db055d40c62508fb2a05b0efc8ee502986d20d6c16c50278f2a1e5c3bd87fe8b3f1e543cb859e99f733ec60a50178342176401e9016a023152467a4cad894232b2804c5451f75393e1d585630a92393a7f8c4a10b153f763a18e469f9715c43da47b786fa1eda7ccc57f0f713dfe2b18fc09ef3) (q (ReplayFast.packedGroup 6 0xdb402881db06323b1c1768a7a80d300ec01c800103f200bc07280e700a204940348ef902463b82034c02f00a204941b68367063200ac1af82db00d23bac76b82b305da3512034c60300560db41af82db00d201f415988d8824b3bd476f8f5323f23fac8e8405186ce0db413a831700a101f676f82b3019e299c76885df03b501a601786d91dea3b3c02d8069105201f2034c5d70f361e643ca91251fda46947e88ee7045a177c03485c31dde2a9432b8aaa824723d443791f881cf00ec01c86d90f2a1e5c3b7846881cb00ec01c80010db21e543cb84690db2180c37081f90f361e643b186251fee0f6c26680e501ce3baa072c1db0c0600ac1b6835f0db21b8416d87950f2e10ac07287950f2e048c0058f1c82470acc4d840e79e563cb44638ed681cb002c77440af805602bc75a8ec5056a39da057ce8b05660adc73f40698bb601a2036c06d05d602361778ee080f3351463c8cdd1af235ec8a68d8280db3a7c73a90591d3501a6368867280b318848f140518ec6411201dc02b000200e401d821100563afc719802f1dda1e543cb81ab00d23a8402886cf105244947f6800b11ea3c5c79c815100563afc2f485e31e0e4ce479a40519c6601a43ca879700b23c1c210805080b306ac0a88eed1d4201640158ebf005e0d9c1b685e91e7223d443a918d00f200b478b842b01ca3c94735922b04de487a034c1ab00563afc719802f1dda06841af836d04ea484c0a884df1e7617147928069084a10ac7838f170bd2179416b82db1e721e2479a8f37056623d43718a730bf218cc8fe40699dda3c940158ebf06be0db40348f070bd20b6c79c878905663542034c02b1d7e41640678e851e72178c79a91f1083d01460058f168077000401d81f700563afc7768ed91f9e01040228e851e0e0ac48378873127e09d479d82ed065100ee0158ebf00023bb401c835f06ce0db4750803b054a0b6c16c90ef1e0e07dc2ec803d062e3b6403081bd10da43ac7fe8f3b0eb6052a01dc02b1d7e0004776803b05623a140208895010900ee00081f71d423bb41b3836d062e3b641758be4805b1e543cb800b8dba16640f940018072081401c802b0f2e00b400085cd0b8e03ec6898ec08003000401c81f5041600ec028802d00d201b402d82e50056002c2d8891d231a077c36d8ec6801700b401c81f5041600ec028800100d201b482180af011a00b401c81f5041600ec028800100d201b42fb81a31fda002c46440af80a22702046c03903ea082c01d8051005a0004034806d05e60bdc2fb83230f1e1e543cb86e30e4a186c6ef8de1122e1dcc19f90eb1c2e3d346d08fdf04aa0dfc03dcfd907a5002e01c81f5041600ec028802d000201a403682f305ee0c8c3c787950f2e002c6f083e51b420dfc1e988b71172437c03d8ceb04fa0a2c6918ddb043a1a0470a88aa80f7086432682ad1155002e2fb802b0f1e186c48b891d21d646347ef8689043a3c6c7618e15005e06f4005807b07020492036c2e500561e547588ed51dba06842e6802f0d6e02342f98619001a24647f681df00163b84116806d119218cc073406d8f2e1b8c3928edf0ee6377a034c001005a014401c820b03ea00ec01580691d863b742e6805b03c101a6000802d00a200e401587950f2e17cc057805b00da473c03490eb00063b1c48b83e50d6e1d9c71f87ff0daa3b02057c02d0be6000402881f5007200ac3ca8eb11daa00bc35b8619123224747f6918d001601ec116808d00aa016474a80af1c8a06ec073c0e71db502be0fa8e5f00a205fc8dd9036811b00ac758802f0be61adc30c89191fda002c11685cd037a0a9448e918d1c3a391409191d91cf501b62f9802b0f2e016c8e790eb122e489403480031d8a1adc6898e3f1d8101a62e681e08003082401680510072082c0fa803b064600ac3c78e2f1c4e38dc7128e1107ca068c2fb86b70b9a186448c8917224a3fb48758925015e387c03681c7012e02340f4800d000201840de800b1c460e0411682751c7605740ee825503ae094481b8291027e1b5420c8e350b764ce4034804b1c55075e3c787971b0a35cc3e0868907a6232445b86e5115505761c0800d0346075c17b829502ba0914347415d8c6e18cc0ae41e9805638942fb861912323fb40e3806d122e43ac2e684fd239e094417281df206e38ec8ca817f1c45077e3b3814a838f00ac71287951c3600d40dd800b1c6a08b4073c6d50ced02be12d805f09f900b610580af041600e40288f1703ea3b6401d8f3700563afc017912d1cd601b40288797005a30b4105879700a23c5c01c81f500763cdc0158ebf03423b642fd805b005e44b473583e50f2a1ffc3b98f390bae1d9c79d86e301ce392c1918337038e35fc6ce82f904ca3a840bf8ca6838f016c0158ebf1e6e17ec0d085d30cfe1a1c79a81df105a21ec78383eb1191039e07388ff16be2d944c288290cfe2322016c20b1e2e00e40fa803b1e6e00ac75f8ed900a200bc8968e6b07ca1b5479a802d205e0a2c14281c71c96039c2338233166d071e81b818d017900b6105803903ea00ec79b802b1d7e3c5c76c8051005e44b4735802d0ece3cec79285370a760cdc14288d31d4213bc2678c2280a300e4105802d00a100ee3ca879707ca1b343ff859f0ee61d9c1048489007503ee01585cd0b923b1201dc02b0f361e5c30486af04a2) (ReplayFast.packedGroup 6 0xba464d8ccf201a4922005c037005a06ac01d8001007200ac0058ebd1e0a054401888291232016413a8e9f0d9e011a02cc02b1d7a17349028f2c806300ac75e803d0b9a1e548928fed227248740de80510bc63c9c73486590cba3c5436e8dd8801700dc016803b0056002c75b802b242613340d581510b8a07dc712803100b2187c48c891b123a44948a7918d1fae1404704808100ae125c8f78e5a80b300ac35882011d8617cc35985a51d82178c762400b805a06ac0a88037007600e43ca879703ee0164358820100ce3c2c35b800b1dfd019e2e28067243a21d47f6918d12323f1490285f31c6e3d3c0e282751d45019e3588795045a19dc3ca806708fa01a479f86b71e3101a632b916480cf14f429b87950f2e002c24540598c26187c48c8fed184e06ac0a885c500e6484c308802b0f2a1b542f7828505160a3c89e8059030601b202cc7950a7600f40de82a50cf647843fb819a806f00b401d803700b210bc21181f71c5501667828427008f07dc71840378072000401d802d006e01a40d5805902a2179479381f700563af40238e3108f600bc79488f50be645546fc4059885e016403381f7008d019e039847b239638da02cc1ab02a21794039842f00b2472c71a40598be610bc01b80690dea00ac1b6835f05b617243ca81f7008e38941598df912323fb40dc822d0dba016201bceeb006e108c03391cb1dcd01b62f485e31e1101a603681f700d101b60d5842f084e3cac0e58f0480d306ac7188e390846072c715402d8076184c000802b005a084201bceeb085e38a2016c03b007200ac29e85370a5e1e5429d8075005a1b5436e828b00d200dc060806323ee415c136806d1c86000c7608467165a373c67380e918f901b601c802d0dba1b541458037000200ec034806323ee415c366807d0bee1ac42e6861912323fb4297853d0a7614dc136802b06da0d7c16c828f051601b401481bd033a02bc3fb80e680db14bc29d85370a7a09b4015836d06be0b641b3879508023f3c3de831700f206f46fa80af01ca01b477c407d80563b3c7588edb1dba3b5430a8919224a3fb499c8fc703763b4473d87311c8900de01c8037005901a636e8db9008a412c01bc5370dba1b34228402d8076000401c802b06be1e541b6802d00fa00dc31f82d9011a03940348ee11cf617d4089891f1da101a601b863f00fa02342fb80ad030e01a2056c36d06ce1e5401b863f00560d7c16c80e5063201f404680ad019e061c2fb87990f2a3a04211894522261c746c18d7f0bc6195474340e78f2a19ea072c75b0cf5033e3cc87950f2e0b9417680cf1d1902b62fb85cd0f2a1e5c7e382b1022621cc7f6832d127e24641e783290b621ffc17684290eb63c7c786921708f602b46fc8f4e811b00ac1b6835f0f2e1e5431f82d90f323bac76b8e831f8e21b4875808d05ca0bb479680cf8eb6443a046ced70bee0d9c1b691cf03ba017c12882751186399a01bc07d0f361e543cb80371dd63b5c74f894b10f644947f68fc71d0643bc782803d243a08b48f38f271cd2002c78a403786ce0db418b807d0f2a1e5c01b8ecf1d2a033c73d90ef1da2108c1f487ff011a2ff2067c7950f2e3f1c158832d10e60f3c49f87ff065202363ad808c806f0db403e802b0f320d7c3ca85f7006e3a6481e82d91cfe01a42f487170eb60b8c77c40699cfe044c77340378f2a1e5c03480cf1cea01048778e9b08722464892800b026a3a7401b8e40819f1e543cb8fc705620cb443983cf127e1ffc194875b05da3a9a034c5cd00c201a4910407d80560d7c1b68eb51d7a3ac403e82d921de18fc75b8e930b96108c693407d80563ac42fb8eb51d7a01f4749863f1cee044c0c38eb680fb17dc01587990f2a0bac03089451d6e43bc2f48e770e2e1a4c3ad84cf1d8d00b601d8001005603ec0168eb51d7a3ac42fb807d015e18fc74982eb00c2252c4a2922121d63adc21489170006185c23d92171d861acc760407d80563ad4758807d1d260bac8e3407d80563b1475e836d06be0b6c309863f1cee12fc067402d80560db41af800105b600ec309802d0c7e02bc03e8b751aa101f6000836d0f2e1e5401c802d0c7e02bc01d807d00560d7c16d8613085209d43c487ff0ffa35c46b78d6b05060a240c88d0519b231dc34388e4819f2dd46af407d8c26014413a8ed71dd600ac1b6835f05b60d9c18c8789209a3cb2016c001007603ec01c8069005a3bac76b8d271d3d00b6034806701f600b477a8ecf0b6224647f684b723ee39fa016c02d0a6e01a403380fb00560db41af82db0c261e6c29e83730a5e1e543cb83e90ffe1e2403e8edf1daa0acc0678a671a9e3b4413186b90bca3b6a03ec5b11232245c7f690eb1f8e252c8fb8e7480d31e543cb800b123e36e2028ceeb05663caa01dc03b041a014202cc05900d2334432a8cd680d3197432b8d5880b3356c66d86591ad9014601d8039000201a436c81f900a238e430186e080a3389c0158e251c521e6c3cc835f06ce0db437a82b305b601640288e3a80b31c84176831914ca01646a34069807600e436c806907d2409a034c03b007200040fc802b00d23af407280e700fa3b12072c02b1d623ad41b8836706da10ac21280031d6e11f423d85df00a2076c72d827b1d860c64763825b05da293203ec02b1d62016c07a8eb70bbe00ac7588eb506ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9e0508996865b0eac1be85570659051e4ee80af133e051c1ca89e1015e27941afc3ab06bd051e4ee80af028e267c4e6836713c20eac1be855707aa22dc86a84fb146243344bf4367960e2a24524899b074a4e1c93e435f86fa06bc0d485570bfe4a4c072432d8bfe2304072414783560ccc0a3831c86571f9492343298ae2462a193c9270d210c6619282f786fe4a2c3d241f183e2269a179c1ab035e0f149d042ed8b6a170419883370e2d0ace0aa82b285d30ea41d28a0e85cf15242c342e395ca2acc8298a3885af1f6c8d442c5830a1df215ac54919850ace3cb83cb22090ab645b90d91346279415789ac84eb15746854201840226d2138c019004a3d7a137c3890cae126c6874265824e0992136c7c70d6a1622129c3bd072644120a3c1ab003e00940d781431eea051a102ca8714624a1453e411b9516460c52840b9947e414c55d40af92d602bc191820502360dfc129827123da16ec00f88b921be02e4283850b083102e64cf855b06fe091405c89d8848b15bc122425382360814057832307b222e442b936d1389046e08d89e0840b02bc1f189ba83e70c941ec40af815e00640128120817344544e240af817226c408d85b50b820f7c1ee81f3220a1c7405740b9823627844d8811b040a094c0bb818d04e225ac05c89d884a7094c4b982711442056c05cc0b91389094e4dd83850752094c13683d7116e436472489e484db06a43f09131273e09b2129c3a9070a030413787e100b244c41eb88b70752053c1c28791035626d414a8325115641a412989ac84df0ea41c283d7116e279486a90d903564e2492481270e420c7413781ab21b24e2409390d524921c8418e916f0cfa15bc2cb85991eb649cc4da9347139909b67f78fb105623f5205cc5bf0b6a00640118655014602e43388f911f0e0ad41624205937626c4102826d04e3268c0c6899e84db1fdc1c281ab075209b44f2856b16de22dc86c90d527121f140938721063a09be4da832505f241a2136c3a90fee01644da832507a222dc86c914923322732102c7f7136206a413687f713ca15c402c9189040a0e941d38a4c84db0e145b788b910ae437c65190f4840b1fdc1c28059040a215c45c83d1064a26d2132c1ab035e2d32131c56f247509561d483ab145109163fb923a8237046c285801f0b76141c20c411b82361fb48d3839f0ab20064012812102ea006401191b0823726c400c80250236267c4e487ed03ce043c2ac896b0b6a00640408407138a26fc0518d94843f3bf4882420f944a0f1c5304205a4862722100c9b1064a26ea0f9c019004a054c0ff811b040226c4012801f02aa07cc0a081ab035208147668eb31d2e39f417c82b71dee3bcc3ad8efa840b06ac0d4820505623a441758eae840b39e41758e72840326d40f9c36502aa06ac00f8025035e07ca0ffc019004a06bc0d4935083fb054c3ca839f220907ee402912683ef15ac0dc41f3862e21f418c41f193b2195c4f041e9933e077e05089a683bb198c0ee86430a5214d4893835b0b2507761ab8363224e14b42c940098e960022056c7490159076e19282e683af1a7c3ea41cb814a028c63741c78ed62cdc59c86551679071607691b50b1106ee3c8854f107506e61d492cd0a7106861d4837d21a5061e32e80fa83070fcc249909c82bf01943c0415d8ac200ea0a8c4b5027213ba0a5c021003a363a09ac7490e8a170a092c56f09de11ec295859a8247159429c411381424e048e240fb86fe3d1c1eb40f58ac6151440d8fe681d31cec383805b0159039e27984af0b0a025426340d7844202cc06b915881cb0df45bc87b6819f041c6f340ad8aee1ed2046c55d234e46a4033815e8103128c8ff407d8ae215643c080650c85016e3539236805f00bc02d90e3239d01e6078899080e7140c29485310f0244142e8406d8b96016c8ae8e0880d34ac48d64067873a4e9c49991270cce170a032c6070a32449a02cc73d24cd014631c86090b85012e41a821e807715142c34039895e158426a40378aca34e42c240318eaa33c43a7402d809634f420385e907c1002e2bb873b0f690006016800b0076184c000803900560d7c29b83670a5e00dc108859707d2066c0c480650c7e00c201bc001007600b4309802b006e0842023c5490ac63d8201bc063001600e41af852f23ee00c6018875702e900b601c8001005a002a018c597234100b61b6921309ba0d9c30884150636040c3ca8797005a1e543cb850705060a14401402d85060a143ff400b8016000401681ab02a217a401b803b00560db41af82db0c2600c43c48d51015e013c29d92130a6e40e4277403180760004005802d035605442f4802b06da0d7c16d9213006200dc29b87950f2e14ec13a80471aa635446aa87430206497c13e8c9b199e49cc4a890531a99011e13a9213099a06ac0a885e90bca01cc057804f00a2016448d891d229e46340238ea505663a62023c4ff0d9e011c15980851c71011e3ca80471de901660d581510b8a186c30f85f30d620164159840c80b31ac41008f4c80a300ac26687951d823b1402384ff110a247430a861f1d861ac410040478dfe30aa018c03b00563af40008eeb1c26002c01b802d0356184c1af878f0f2a1e5c1b68151242617942f48f2705b63cac0288d551aa635443cf87890e861c8413a81031a8a3a7c92f827d0762) (ReplayFast.packedGroup 6 0x410411890648baf0a140b08cf707460f5c45c90df06ae0dce05c8373222a195c51a421f87d20f741ef821e8ba7128420e45cb8a92203c7f345c789e63eea2d8c39519e10b6e0d781a905b6036437a896f02a6262c2a780cf19ea0e8c805899a819f0dfc1eb88b921be06bc0d4854f1fce330c4be89950dea0cf406782da8b4b06b40d4839b049d167e2a480fa8b2f3e8c92443118fda253a185c31106160dd2008c05d011200422c6c923127514f639b829f0635131e2a8810f098d14de23c8244888b197422245358ae6064a298c39f113d14be1c48cc50f4d1466642925e8a030df47dd42fd86f20bf225dc379097500e6279803889ff17cc6fc42f38e7a0bca0eec7d903b905462bc815083af0f240eb414b802e052a1b7c36306dd01663f0805889fb00ac765422f846608ba0b3c38702cd0b3612d82cc83b3068c0ec42f1875a0bc226ec79324a909e60ab827885fb0c9417e44bb874a227225bc01b213112262ba892c88d30e9c97842bf9ffe0afa0e8c69703a10dae1b5858c85f70de417d4467878a4e6a228c3890d3508de1c4823688730ccc4084437873a39721b8c3c526e90dbe1b8836e886b15dc09a8780885b15dc215c393077e057e3ee815f0f7110a61df87e32339100e707858680fb1f6c03e43db835a06bc3cb83bf06e90e3e3ca93a282c305844b543738032007c01281af0352008c3d186cb0dea15242a982db241202bc55f40cf83520e5c067899e84e30cf405742538dea076a0f4c325052a21a20f3c38f080629420cfc3251b910586129879502c20e740cf9105051206620cfc3dd074605841ce81ad035209c41e383c3030a067c214837303ce093c32281e887a7158c41941e983d226b44f28563106627620f3c253033a09c41e383c3030a0e8c21481e903ce067c1ed83d283cf094c40288cf03cd10a6145816083cf469c0f3419f84a605841ce81ad03522bbc0cf8d970cda079c127419f84a62a040f48af3012229b454a837914b60c941e888b715de435427d8add02c20e742df85bb0d5e03c40cf852d0eed0b0e1bc903083d305841ce82b304a60b0c1df81e8858705841ce82b304e1058600c80230176058210ec0db012107f61bd81b883d307f40ca41618f2a16fc2da816103d20fa41c9821d07ba4414298917d0cea1b5c143939f1c3107a60f4827184a6066a0f4c1610b7e06ac0d481e903fa0e7c13a83c705220b0c108841505a209c220ac39f0aba37da161c6d30db2469a0f4c25303390586129807503d2041c4e289d304a6151c24b841501de20fc4208857117a241c0b082c3033a10a44f542c384a607f41d183dd03360f2c4d3925705862a8220ac0a5134d07a6104807504a6105413a81e9085603bc21a8ab7085a0dca21ac49709322bac216c28f033910ae0f48253107e215c216842b14da28bc8e289ee885b2adc4fa8a350a962182215c83f10ae094c20f89eb033a27ec214c21d050627a44f684218aca10da20fc383246110560d781a923f51036168834088070ecc508440187560e9c53143e5818e126459d92fc84a7277410380ae843b05543ca8252833f16fc2dd82510d5e16d40d5819f035a17040d487ed152a25a495e8a8115e60244343879314da0de414a832507ae22dc45c88bd10f2495444d8841103e1c94394821d042a28f41f286bd0d7e19142e383e1049e232437a87710ee6025c41482bd2112419c7e980ee87cb126455b43db83fa0ef41d183e508020f6c4ec440195322a841fdc4a108690f962a281fd077a2a3c56783db8aba0e9c25083db0a2e151456c8f7f1066259c32288231ad20f5c1bc8a6887b712841d3843513c90f4e1e389ac871f29444c08a991422435c5504373892e128455d436d818e440a1afc37d0aaa058a196c1ab071e0fa41ee8ee51dc644120ffc1af03520e5416c411d872a0ccc0ff40e589124a6a034c06901ca141c4ee40e593ba02bc07281ff072a267c4f089a70dda2712072c069133e2774057833313c226d41d2832306fa006401285ff023a1bd405781af03520b841ab836d015e0ccc19687f70aae0c8c1be85b500320094203811d028e0d7c1d580e50bfe0dcc26084bf213d0dce55886ed146d0d7e56286ed14910cb61918557136a27941d2832d06bd033e2ab837d07ae033c661436d8fc246721b3ca53142e031c4c3406980d22772196c39506d9051e0d781a9240501a64f080690ae2267c2dd8019004a06bc0d480af0fc241d40a3832d06ce1e041e99177023a0dcc17043d3933e01a43f0857120ea051c4f0832d015e07fc1b9c3950aae0ba41b6c9a71b3627621b3c357015e1f842b8907505d207fc191837d003200940d781a9023a43fc170432d80d21f846c487e1015e006401281af035207fc08e82e10ec21f32124c76d0ebe0b7a0a3c069261e01a41e585c1079e02bc3cb85b50b7606bc0aa8d570fc202fc00f8025049209cc4884143874a03ea034c9e113ca277405780690646267c0d4855719ea2dbc067c6f51172033c16f40d9835e06a416d80d905b101a64ee80af133e16ec0d585c1035e051c3908759066607fc1ab8395062e050c5838a490aae01a44cd4143804a007c0a180af03fe0e544cf81a9065a2b942b38a470352267c057832d075607fc1ca8357035600640d6802306ce02dc7c6926502fe22dc7bd90d50f9219f412d827b14c1)) (q (ReplayFast.packedGroup 6 0x279200cc079004a0f1c1e780690b02058400c81ad003e008c3cb8cd501b2496405740b78cae3f82057c3cf04020f6445c90df0a9207c436540799c0e01a603c83e900d205844018991012229b45788a95100e0bcc5408325074a210c565406980f205844f08161016e033c171825500d205840a38553138901a6067837f02c20b8c05b825507ae22e486f83e90ffe02bc0348397067a0dca067c3e9137502de3f089dc80f301e4898802480f3279403c802504fa02dc13889dc816f058401780b7031a054c2da85bf0ce600942dd8019035a007c2e081af0352008c10280cf1f1633540b5816f015e1c5c08d901b212e41247c99093056e08cc517411b835e080419a89a2819f16d42df867303e23d2a05bc06913e228cc54c898111622a72017c283004b02dc1448025005e033c05b8161023629e45448a87149a2a0c43b8169116e2a0486a8f7e823705840678025016e046c401807903ce04744f08401035e15241bf859f19860f5c37a88b7126a43540ff85631c9e2d8416787c709e21c8435a878715ed07fe5318a7504ee2b6208ec025019e046c0b0880300f2079c200832304160f6445b88b921aa437c08e837f23ca33bc37a81ff15fe445456241ff86fe15242b18e4f16c20b3c3e384f10e421ad43c18af683cf033c0128aa103fe2a644c08a5102830ed42a483fa823b29845838f7f15f5046e0b080cf004a00bc05b8169023a079a012c11b005e033c05b816102d2009401780b7051229e2012c161016e033c017811b02d226ec00f802507c60fa41ef818f07b60cb40a08efb05d63aa20ffc0b702c20a2454e416993c20b8c174837f028e145c2a78a1b131606e452b414786fe0f5c45c90df00d203ec66186450dea16940b48147015e2bdc88a8abe823702dc08d81ff05660e6c0ce41ff8336046e14480b6805f02dc144802f02360672017c0b7051202dc10f80d90b7e16ec0678153073607fc357811b05ca08b40b081ab035e200c7728f51033608bc0bf831704160824176802e845f08c412d89ac843f046c1ee8eb88237046c4ee402f9c7a3b9427e8f3d1eaa17242fb802e83ff1e5c1e29104823b0b8c4dd411b819e02dc057833303fe16fc0b085b5023a05a433885a481b3054c1cd9104819f0a2c05bc1610b7e16ec2da81ab0b82033c485811b07c60fa41ee83df0462092c4cb897712e625ec3c88389029e0ecc05b83db043e44144cd8ee5059a096c4bf826525e902de3c88977003206a401181531d923bec05b896f1ca20364117897c8497046c1ef83dd07d2058400c802304960ab48828153016e486c72842ad945a29842df85b5051e19cc9c28a5c8497033c2e085b50b7e16ec485811b07d20f741ef823102c2031c5128a0b23060d9a118ce6f1ce2441208dc0cf246a058408d899712ee26044bd88771172437c82989868237033c0b085bf0b7616d42e0811b1466291c11892bf05b6292208dc291019e05842cb82ad0496046c52842ad82c2033c67b82db04aa0ab41eb42db82c20a44067824b8b8216d42df85bb1216007c33c82da8237046c54e8a25160e33dc0fb411ba3062a2c56291832066285a067c0cf090a092c08d81550032008c1f483dd07be062c0c79105016e27ec4c8843b1479092e067824b090b05540b080190046265c54e8a4707d20f741ef818b220a02dc501843b8142394a125c0cf049610ec4c0818b12dd10ee125815508760f7c0c583db140e27ac2b185d3051e27f221dc0cf1375092e2c0824b12d616040aa81df8032008c0ad80b7033a0f741ef910503be394a067c43b090a033c1e7829102c233dc53092470802298c1eb85630bae22dc33e8f408877058467b8485019e0f3c148843b248e279221dc3a707ae22dc86a85630f8e19f42eb843b132d175e2a480fb059e191424686df0c5218ac4ca849d155112160b089d305c70634034424b82c2165c067c2e307d20a443ef8161049633dc0678997160e10ee560854705f3125c16740cf82c20fa4148824b0fbe100417c80cf13150be62a4816107d20a441258cf70fbe10041eb88b921be271424b9053059e2922125c24b13010b8e1f4816113c20b8c08dc11b13010b8e4e28995250a269a16dc69d094e1f9492987cd08761b7a118ca2d2066282a102c16106ae08c410282b313360b8c550420587460d5c0b082f9040a265c4bb898112e625ec4cd879106fe08541eb82db029e0f1445b897d090a25fa17cc3c913c908160b0829104960814171cb0714924a14562420599ee0e8c1eb88b7078a08141718a61148e289410a81b9018e148417842e385c628b49428a5285c7436467b82e314164a2451c919914850b8e3c89285042a0d9c1788a1684972a7408dc11b146508c64dd83a302c208c414882f9031a0f0c2cb824b0c522772125c019003e092c17180848b2f16fc2dd85b50b8226445788a5b257e460c55b42e38b6a16fc33c8cf707ae22e486f88b721aa1efc2b18b610f8e1c8433e85971002102422082e30f1213ec37a8cef150d165e36f848d059e15244f042f98462058467b83a307ae22e486f88b721b21efc0d583cd05f2165c5059053142d165e86a90d90ad6165c0bd42f9932e29841578a248463058467b83a307ae22dc86a90d90f2616fc2da81ab03520a141e383c10ce6175c5238a25150e053c2b5926102f6492417a82f91156) (ReplayFast.packedGroup 6 0xd744cc44cf8b2e28142aa8ac288bb133c924417b82f6271a21cc9cb09ea273a1b2c0a920a90d7e2b589a4848b0fac1f78fe70dfe255a0bdc35f24160d940bd89df0ab609144ed42ed892625c20bdc2ed13ce05ec0dd89c1134210e44b64335866a431221cc49308b905ee1b2817b0fca1f8457c417b88f610e40bd81bb0a26278c6de81690ebe1a647e5417b8ae2154c3c8847b0376144c83a818d134a0ea44e789b70ad204b40bd447b8a0e277a16bc7e505ae469c2f18663026a1f3221cc36513b50d7e4b6835f08ba17ca176c2ed12da0d7c22e85f686bf06ec24989c085db15ac0a7879309e20d941f583ef07da0bb421c8847116e23744a889cb0986131437a810713be141c6de89cf13c64d1c7f384fd136e26cc19183971f790bb617685550a9a27e2176c56b029e0eac3c984f107d60fbc1f68847066a05ec42a88b711ba258c924835f0a0e272c4d089cf2486130c26292690f6e4d1c4d986f5020e26a419182ed136d0d7e1f583ef14022b4c1af92690f6e490c2618107148a0c8c1778a730dea0e547de8a84887306ec1f5854d0aa62b445518ad70fe2469c7ff8595213a124c4c643658b820fac1b2879307da0fbc2d2856b029e211c46885fd08d6196419a896322ea170a1b2c5fd0876278c2fe83650bfe2c141cf87950ab6054c0dd83eb05ae1f6c21c9275234e427423d8fcb0c1a1b9c3aa815f20a117fe1b281bb0fda279c2b891a72352178c3ca855b02a6475438380e902be150425c8419803a106221dc3eb07da10ea2fec1bb0a310d961b289a08b4b0d942fb4519892212644c243658b4a25b21aec3eb07da146203ec36506ba01f22efc20714ed17661e4807c8b6b0ea407d443b86fe154c2fe41bb894606ea194c37f0aa617fa0ddc5d908760ca40dd85b512ea289c50c85590bbe06ec22e849914461fc404045b592da15cc21d85b50ab2166c3f885df13b616944e345b58652278a2d2c49908b914d629a859a865325b42ec83290bbe0eac96789c6865317644ef83290fc21fdc2d2432992da17644f385b50bbe06ec3028a1914464bf4194885726422832302c3cb25c2276a300c297241917fe1f583ed093217f632a8f43222917662f985d88bef26942f9c18d1341177e4de818f0bb306ec4d245d7829a145a2e8c9830236267222ec3eb07da4bf42aa845c8b8726a413e89ae837706ec2ac843b01021fb44ef45c18a9a272a28bc3ef07da1554051905482f7053c1f783ed0a4e21ac0bd44fd86fe47b20ddc9e30a2e272c1d4814f07de0fb42a785c10376218c0bd89df0b8613f44f345c380b210244db812d139d145e4e589bd032225b44d085170b8315a42dfc409139d145e2a78791029e0fbc1f681bb108e218c42a8539235a145a2ddc7fb032226844ed896d0b6b46144e345a5958e0e2c1f58b01133a12640518ce082fb12cc02d40e3829e0fbc1f6852710d6217c0be80e302c9165e2ab855313ed147632a8e2c8a3319544624517935e09fc4d444fd8f220fbc1f685270913208c5b744858ae21f842cd447387de119e09684d511da21ac8a4443b8a16277a21cc3c500f910d61c68ff480ff078c19b83c100fe09ea216c3990e1e4c22215c57b263110060bb815b22350fee14b833104b23224013407b87561e4c10a837b00f50f7e66f8df286db028c1b6853887b70c5c1b9d121083d0dc633687d9234d0d9e2a98f72866b0fb41f7883a865b2fd41928c18862f151c7b94315814a0854410845085e7155446f42ed852e3572136c8bf115a22dc86a83ab0ac61524136859e85d71f847e542e9a55a14c2011c65500450b8e25091b8837b4c8c0de415f8bc618ec06c40198032057a16dc01908550b3600c842c8567006421a42ad80321462004c0190011014600c805080b7006402d4135803204d2032c01900c9019e00c8066811b006404640e9803203a203ec01900f9074600c81d0853300646dd427180320a62132c01925a1095600c8c8484970064233423380321472118c0190d4908be00c86a2843f00649b9420f80321222102c0190d2d080600c934883ff00649aa41f180320dc20f3c0190629077e00c8438835f00643a541ad803217420d5c019202506a600c927882d700648eb41698032477a0b0c0192399051e00c91c8823b00647e6411b803211ca06cc0190b85009e00c8026819f476c28140b986f20b3a057c73b253501e6184924680d302a496b9268805f428476990b1084e3db2012c12104e9008e2a980fa80330094142802502c201a400c899715f600bc13e8a9d04a233dc03c8a25041e02bc58380dd004502be0d581ad0ac60eac1eb88b701ba4354812827a80f333dc25084310a8a2b52011c1ab035a0f249b2401980d200940d581ad0032008c05780b900f226044cd897307ba09fc8f5897712a2190203cc0690032008c03c80b9803200941418a98815f01a400c8581004a05544b580af15320fa413f818b03be27f2057c0690046006403cc02504fa0a0c5198aa10ac6174a011c01900d21604012816100460acc1ef8a99130209f451985d30ac2496c54840238032009401182831301008e00c802300d2009413e8283146628442b285d28047009454c801f87d244c200cc0690b020f3c0cd8069004a006413e801f06fe152445c90df0d96008c32b89771492128416740239172437c05c401f96de))) (q (q (ReplayFast.packedGroup 6 0xd8437987b50d320582177c1d7001a490c087885911c20bba233c73f0e6a0362232c3ab26563f0221dc4b3258110e634a81dc881f19bc1f04407874e4b3a04ac57b0129100e04b810704e90d963eb82fe86bf15e40b5818886bb05ac0ff400d81c600344ea434f81ca2442006c0e9001903fe8d9927681d3272c27c84f30b7e2702005c7d7001605a431c808c81771f2c03240218bba176c29840178af615743ca81530fae46a48d391d500ce1c1c386815f01d2150425c8021002e03fc05d827486530f2c0ff430d93ce272c21484f3139d05ee32b852e8077273c27989ca801b00340eb89a102f6062c4d2879300760b9a177c3eb07de151426242dba34e1dc4298417b937a00341d581d70ac61e4c1f783ed00763eac1a48fba801b00344ef404f8aba013a097c3cb0e9a4ca204ac7810faa1a74403400d93420034071809513ce04bc0bd82db15be10a454b42db8f22152416d8a9305ce0d7a16dc42905b6466454d42db885215243c883ef07da0bbc16d8a1285df1cec94d867d0852260c2508d910caa2a320bdcae708522a7a097c9e3025e05ec0ebc0e313a905ee0bd898903ae263c39d82ef24961f7c4c942efa332288a0ebc495087504be0eb812f02f60bbc50e830d261e2b82186cff11206243486f88230c8221dc51d827d14b10bbe39d82ef24961f7c1868329117e22b47f88abc865321dc52a42ef879e038c0cd412f81c60244537812f1599075e19480e303ae2b7c570817b092e1f7c2c58a1d121a4bb4411887714b1075e19480e303ae466457641d7865205ec24b858b1206243486f882310ee075c52f827d06b9075e39d857703ae1f7c9258a0c85cf0fbc1f682db829e15947d54245896a04e408b8914812b025412287d7158d091604a8ac7012a2ad48d482e7234d025616d80e3048a1f5c57a8b01092a2b6c2a383eb07de0fb4177846b0c8a14c437a84c3012a162a177c87f1025091616d839f0aba038c8d391a90c8a1bd4364824505de0bfc1738a1d15be15941a842ef848a038c1f583ef07da2bd456d8b010986125445188e285cf178c07442db81c60fac1f783ed20be4c540b487eb0c8a091437a82ef0986238c441846b05ce2b7c16d8af485df2b2416d8ada85cf123c17391d515d10b9e16d840f155d0b6e34c800a82f715940bd424581c600ec566854d157105ee0a783ed07de1e442a4883b12060b9a097c54f0489003607189d51342003401dc5451395003607189d507de0034390803a801b038c4ea83ef001a00ee269881d120a34da006c0e313aa1584266800d13c605ec4f3812f01c6275401d89ca82f7038c4ea8561099a0fbc1f6879313be05ec3f787eb137a276c1d5896d20620d247d5417b81c605ec4ea412f81c627542b083ef05fe269496483c508ce26da006c00d136e038c4ea856107de0b6c26a812d05de26940c5834f13790036201879101c627542b083ef07da0b941b284070b56003c00685a702ee04bc42889470e5d0b6e07182db13a90d96071836513a9100e3c880e313aa15841f583ef0e56277c4db89cb048a26cc1cb83330806049c01c88e9010e131426181070dea3ef2201c29701c6275418d83c3134a0fbc1f68402880f2694201c14f1f550d3e2a4837f069d0d461f583ef07da3c447878faa869f0fbc1f68403069e0d447d5436587de158466042db903a24142c3404f8af60b6a016c39f0aba00b413a804f0b22101c2f28530866b1de43bf85028377038c50f84951a36288a0bdc0e307d60fbc1f68fab1e1e3cbc219850e807715141cf855d01c60fac1f783ed0fae00ec28889011206021c26284c3020e1bd40ba85311a7a3c0c780884681c705ec0c880e3066a2682071c0e3037610e44e0433586ca272c2a8814d08ca05ec07183eb07de0fb43c98527108e217c46e9243098a130c08386f5139e26cc5b4833486cb0d944f3446586ca038c232856b0ad22ba2232c36502f6063c0718a1d0ace28aa1b2c17b03220d9219ac793029a0cd439589b6883f1f6c8984365831e0d944d2433587de0cd21b2c11b13c6038c4e78791029e15c41f783ed0ad226842ab852710d645244db933113bd0d7e0c58a1c86bb2bf48298a4085db0fac1f680a30aaa11b2071c47b01c605ee0bd89bc81c706444e3856d01c60bb428984cf1342144c2aa835d0b2e25b21aec555029a063c1f783ed06ba26744cc899312ea1e4c8a3895f0ad619141b2897886bb15540c783eb07de0fb4051846d11b6220c42f923110960d74513856b16110d760c7811b0a2d0bb60c780e3138e26840a6855506ba0bb41f583ef07da266427e8975228e1e4c2b5864508c90bb62aa818f07d60fbc1f680a308da236c441885f2462107c425851908520d7c17686450ad6451c5134519831e26942b58b0302362c121afc3ed0aaa0fac051846d11b6217c20f842906be0bb62ef8b0881c712344e3856d03761464176855512da124c55387fb1a36166c0c78559092628545568aaf218215ac1db838b01c50bb617689f28a2f15648a3859b0c8a145c3c985a50bae129c4ff45a58ad6129c511451787d60fb45048b010aaa257c235882f14950d7e3c9814d06be145a267c1bb099e169494b89928b4b124c94b8aa6899f046c267929715fa264c4ff859787d60fb447943e387c60842289c7f50b76278a27ec17b037626244b885d10a32) (ReplayFast.packedGroup 6 0x12ec0b08d92835b24cc0d645398a8e13e41f985851c4211ba25dc1ad0f9d0fb60528539234d06d61f68c13036a2c7c1e483ab121a208c92b8bc087db0a2c2e143c9862e30c20dac19d0b8603a462881bb033506ce1bc83ab07ae22dc86a924921b24e2445c889b03661c040da84ba86fb02d401342f586fa0de463941b3a1aa45bc2fc8725025206cc28981110a5d0ae632981b5047106ce1c090d522de17e486c872524c20bd409482b9036606d42d542e98c261dbc174422f87da32fa07ec5fd07920e7c0a98795221a1f5c8d491a70e0e1c342db822f1f161c7c07e85ff854631ec13a45fd8fae24cc03393a7045e1ce43e745f78aba17ce3eb81148b87312460985c318962c7c5e08c310bdf0dec2508547014a19642f992710a3e11c446d8823112217ba2f9c37b1206243444588230bdf0ab41a692568617078c8f541ed873e1e5412083310d520a5c11381ed1b1d0ab605286590475035e1ce83c702a608842b6879501ae037492f82ad061602d413d802d04ea08c402680210e1a19bc2f745c384fa170a2efc66f0cce03622eec2ff0335170e62485c318962c7c1f78bd9186231442a38f768b87170c0cd45db971a4b3c61845c38b8606722ebcd311bda101c64645d18d02192435e45c381d20d9462641a183424922008c5cf00210d9e9b6912106cd07f62b581fc8b830eac96745bf8246436448085650a8e23ea262c3ab0989004600886608b771f9c8c445ada71245bc37185f9018a03cc2d5c4e70a31169e2a48589223e414a050c0a1014a028c63440a199da028464145a58aca4514091459789424c02074c0e9189d122641e883f0abe215c1a3923081d32c7c00f84891862165c5d383a9250a2f040748bd9004616922c6c56b0752008c2a9837f01f6330c1eb865b0c9622dc86a900f22de17e4371858c81d3165c5d3928517820ea42a9903301f6314432a8c4b0fca03a46264597a50a2f042cb8bd9031a2e348c285a58502312a2d0c6290f09165e203818d1719163634889290a4d15b63cc88248a73191423440119246149a002c005002114ce002901683b300140ec452f800a1f42293c005109d1466002885c8a2f00144644513800a16b2273c0050fa512a600284e6890b12a42424489803e2c7c6098513050e312c0c884891719144e609801f0a262c7c5ec8191171a30c428b936d10aa436468d82af18a1144e00f8c1318962f6458f8191171a155c61886550932144c28bc18f174d144e05182668687195424c88ef0d7a0d1c1a190e688a3085422844858a161212287d1031c9113f63f292e089ab16642ca909e89a71f8489844cf8a160202133c0c701d620f441f90d910fe167429c401f9892099c00f8b1f189e304c2678c4b09aa2f6414084d289ab133c6258877117e22b426a8c5106ce30c226ad30f1899133e2678bd904fa134e5e092851861133e1d3859f0caa30c2262c3a71a6911ee32e80a512b2256c44188ad114a11c2239c45b26dd100e052846884cf312400f8b1f189e11cc201847b04ce312c458827d1781100e2398c4f003e2c7c6288403189611ec244c8b104fe2f02201c47b0ac631342018bef07b630c2239cc4f003e1224239403198d600c2244cb1f03162e3468d8c4b11620a245e04473989e007c6268549163e2f6462884731ef2312a239c47308f7062c5c644738ac6100c5f7937b1879100e3fc833b051a2f048dc8fc92382127437a84f126f2308a1f5c3851029007e00f819a86a319842c68704861b1224486401f98920c341a8801f18a10d461a88b1f189e2e9c5ec840518950d461868d1b18a10c366248351163e0fac13f830c87df1284625430d861a15241f68bd92686312a1f6cc991ef232e21f5c28d06a331241478563163e313c5e085d318950c3665e8d3326863812177c55d1a210bb6322806885cf1ce47e540e9894e03a215ec6f50c8a0af420191a2840315ec10042bb8a46148445592af05750aa63eb893304010a7e1c88659015249a41a692d5272508063c08733040109b61d590d31f81075e3ee82fe83771f6417f4197874e3eca08ad1d500cd03a63e6869d0e6647540d581d10c461b7a071c7e9226100ee1db8793029e436486a82f51155003e1368b6e801b382c9384005800a00340ad80e30339001600780e903ae00342a583ef07da00144f18791029a3eac2b089cf0852277a002c0e9001e075c00680050b16271c481896d10fe0bb2002c005007606ec50c403b83ae00ec24b84950552264a01dc1d724fe26242508abc800b00340eb854b000a00ec173879113c503a607489e6800b00140bb80e9001a056c071829e800b00140eb856502ee03a4006854b02b6038c01d82e706a23cc421981970a2a10a44f3403b82ee00340ad80e3032e003e07481d7061a277a002c1d7007600340eb854b05ce0d2c2b285871206215c0b180871202239c3ce80e90b560fbc2d382ef08e6134c3978943109224e4002924315b62b4c6e68a7e800b00340eb854b0b560fac007800507de168408a870309850bbe074800d03ae152c57482ef15c61f5c92283511e6210cc7ff429f832e1f744f340e987de0fb40eb800d0ac6152c3c9814d01d23eaa0a4c73d20ea14cc14f81490e3e1a6434a81611b26036214fc29f24290bbe56482ef14d511b63ca86c3248a0e64387852b0a5219a43318073035a)) (q (ReplayFast.packedGroup 6 0x5dc00981052236054c1a98171081200042e585d59256126a2e5c1e7096a24221a9c58103360ba492f815b02ee004c082911b07360d4c26cd1e10935130624e84971ba1126e3028bf886a714ac25a8f5c85d316040cd839b027e04e40c0817f074602d4174817504fa0a2c296839b02a61ddc304911709821aba174c5810336102408282e902fe0e8c05a863f051616042558dcb03f10ba62c082a18516200a082c581033615746cb82e90a1212ac26f861b05b609340a985790f2a157416d866f0cce119c3b882a10ef60e6c19a850904ea00748fb861f009a041426c8352820b15e40c48361020a08447f9820e854312d415089090a82120410742e98aba16040cd82e90c3615e41cd84130822172c0a884ef0c3e12cc2ef85310e1a036405a8225093609d22e5c7350eb61752174c581033604fc0168d97002610246e582e90812365c6058bf9188e317c616832509f232b2187c39b02a604e409e818102fe05ac187900701664d4a29ec58b236a03ba260c2a325d50ba62608db483f33db44139002802733f42c0819b05d2004c09f81f8874704f409c900707450be605a816a80270ba42c0819b002624ac0fcc2f908e50416259938b09dd004e174847300260ba408280b50b02066c0c2839b05f21d0c145880303860cdc8bd853d241a07e41b487851142093a082c581033615e40f3810508e5164e24e8d6088e7303c5f384731835041625a815305f21024241829d000215040b68104874704e41cd816b024202cc0ba852d02b10d4e3ca890885d3004c6cb855d0f2a16040cd815305d217f448090d50b960d4c09c813d0c3e02d431584df081245846838dcb271d0d4e6cb855d0ac6160475d836106c60e8c3e387c5082219f439080670eee164c23a853106a619bc10745cb8aba1e542c085cb0335186e208806685d3186c495863b0272060432185310cde199c23391a91b2e158c26f84091b9616241678907121a0de440f882307b20c8c3c482e917e5190e1cd81530e0e1c3437592eb0822036231dc55d1d760d841b1841100ce18ec298866f0cce119c1a980d88c77365c2c9867d0c2e1ea2315c0b50c47010413a459387361dc4383870d0eb61eac8d981510b26036420b861f016a070c127461f8242009c05982748c3715743ca85cb82a62424259841100ce172c2eac5df0a61172e1cd87710e0e1c343ad87ab02a2079c20880b5038603642dec225049d004e60c85810336004c40082f9125616f4495813f02a6160425a829d020a466c204848302da0544000905085f30be42e545bd8ac615e40bf81e7051616f43908b6112ca22b418b8589094230d22dec67b038602d41cd861b09e213bc295840908fa05d440585bd2172000c16790bb213a1b8c1bc85d48c370eac2b18fbb06f2172a1a9c4b30de503fe8cd80fe80271604306855d0f2a066c2bc8153002612d42a0919b090605444958352802716040cd827d0025185e2048dca8027160430685b90c2e24ac1a0861b002602d40e1828b227a09d44028041234e084433784090c5d186e09082750166186620980268c2f18342ae879502a60a2c40291a70cde1c6c2598908804b005401244c19b5616042608da086fb02cc1be45d78a8a175a0f7d369082206ac0e8862303dd165e63a8d1d1a0234642cb8d168c2b01d406d460da35214c433688048c0b2f8c6238c0b04ee31922e5cbeb0b962fda285c37f059d0be663a850b05f230ba285c2f91872142c5ff42f986f20be22fec317181d176e2a285471951175e2a38de88b970dfc17c45979fce447c7b9450b864a1bfc17b44c189561302274c69f09d113165b5849516ed130627c93588937013412744739822125c2b185cb0812341a1fcc1e7027a0fbe0b583e5a00e11ca1e4cb4116b62d545a985631efe126c4388fac845f0a2405041b58b0200640ca41af8ac6314208ac1af2459007600e801302410066050828f01420a0c00c40fd8aba03f200cc0a107ba2c7c08a80e90142157400c819107de0f9411783f9036a0f22117ccab0a8e08ba1f7ce031c0234bc9a18cb687930f242c485471bdd0f962cb83ef1c010c462ae815307261e541f4917d2352178c33382430f66033c164871a836b240486c812317b100661c9857b003104560c580a1836a04541f28c13189a03a42b785590fe2129c2cd895f0a16028418882058e1a1c1c3ba82050dbd028658f8c31014202f43228b1f17820a147cf849318fe01a469044199f363e542608f8287cb31340748115005a06d43f88559163e129c2678c31187a060c61142f58816051a08acb1f01d206d4609811505ea0f942fe913118a10f961d585da85eb31341cf85d9040e06346288ba717de15ac1bc90dd018209f420c4115989630c430281151826175c58f4115963e03a40da8c130c0a131424c8559040e0bd408a83ab05224b3c1eb839d18e222f4893868726bd045658f80e9036a304c30284c50c1a04546478d3507ca32fa08acc1301d206d458f8605098a156408a82908c1b314407481b50ab210dc14844c58fb613149678b8c8c0b2c7c0da860501d2313400b8c508c0b18149a18bd88c0b06345d345fd8fb631422e1c63b091510663f6856f0ab21e540a98dbd234e1c3438385b702be08c42a0848b0972128c20c44bb849a09d20dac1b51891077634f81dd231214a491687390e66) (q (ReplayFast.packedGroup 6 0x1de68482b51855014e1048788805300a41168095271e070c029800324ea0ffc03b85c51fa221b47f68941123203942fa92050e5a10bc3718f6881cb42bc80f82b7097e1b8c0de40bb8e7615dc2c084e503361e5c0a9929b09023f9205ac4df006b0084009873b0b0200d204acf9d1ed603848004035869e066a010c581033600d404a80bb002615742bb879702a609f405a891112560be41d1834100d609d4315804d026a084494d8481004205f42a040b584fa15743cb81530b9602d43158275020a01341a0806b01ca04d609a8021042104c6250824e820b09d40bf83cb0aba15dc3cb839b02a633243a6829d0d4e242404184b3009a177c08240bb8cce187429840958b0202540cd40b38aba0e6c10f86a70a62177c05d843a812b00d400983cb048a00b404180b5039a0464315805281070fe40ff40358b02066c0418035002602549938248812b02cc009803502d60f2c041867b0d621efc2c0822d04fa1a74993809500d60d043a2874903a2171436e813108121bba098d0852102420c83186330bf6068c34689271242145c32f86f90dee357a059c035248e004a041c0350026160403c819a806b16040cd80130b02201c0988c19006a09241e580bf24961d1413e805b18c22f7c1d382b50b3e1bd43228245039e02cc0d540358b02066c0f780130b02201c09883cb017e492c3a2827d00b601ac0db80350682421c99a84ab08fe0be41878083196500d612280b3006a0acc8434035839e0a942e2822d056600d20dbc4a10bc100d600190711f3e00d40df91550416082485881b71ed90ace0e79335095611fc174811901060ff40294249865a301a0f7c5810336004c2c083cb049207bc19680950e9a301a0f7c24903de004c656828b05650afe24b8c3685670f2c2c080950e9a0d0440380bf211a138499a9087049f125c61a424983de004c1e58581048a09f404a8e0d0e8a201c05f805b0166073c63a8bdf18c20e9c661859f0dea19140d541ef80260f2c2c081ef049202543a6824f065a2fea127c3cb012a1d341a0867b2336422a124cd4b1b861bfc6d941ef80260f2c2c08e0d100e02fc33e81ef0b16241c40f8c1b181e39b460b40b3816602d41ae41ef8942125c6d341ab8736093c6d28223035505ae1e586650cd604d415986c52535004e0b58013165105ae00981ef049205ac5b38d9716462c6c24a87a91b2e2c8c343827d162109260098b1683df004c5948013164e07bc1248013058e393a0f7c01303de158c6b18b5104922d3c24785891206437c11941ef802607bc59442a196e62db45b183f309f20a820f7d2350492004c0f782c71c9e2c9a150c48f213507be12482bf002616045a98b4f16a20fcc27c848f03de427c183909a84e30ccc30041ef802609240b582bf169e137c92f81ef079109260098b2900262c5c1d58b2702d614242c0824905420dfc13888b921be33bc37a862d0f0509c61ea83230c5a1e2a124c013162e0eac2b18b270e4237aa119cb5316b23f9c5a541f585f2066a0b5c013164904161278369064207d418d40d5852e0c82066c0cd1061004e2c0819b0026091406a80b3016a186206ac1050b02066c009816b05aa092406a919b073605d429582450af213bc20883fb26c208ca124c579125606241b0836322b2466c119c39b02ea14ac13a84ef0826146c13881cd05c106ae209826482d704142c0819b002609141cd84cd02d60b540ba82330a1206ac13e81e701aa073412483ef067a0fec081847d05be0a2c3ba8dcb216242ec810903b210e41c42fa8692857f49d415f41ab8a1214b42bc858103120f1c0d583ff03de1ddc30482c484670e6c16a81750a5616040cd8013020a05ac122857923c213bc164835324be079c204847d0206073419a8369049e08cc7ff8dcb067a4274856902125b612f21a9c19b07de07340f342c98af20e6c0ba852b09de14b40c4836106c6056416483358736073499d876105c10b562c0819b0026091408c81e70b02066c2bc8105002604640c4836322b20b22015c02b26810b262098270858b070416a41ab86c20cf4974416b848a15e41cd855d04ea1c3c08c816b066a079c0c48361126905ae2ae8d690cce19bc23393690bbe09d408c870f0f2a09140a991b3082e180c13290070f120b140ac410589be09f40098581033609140bf82f907360b240ba852d02d6073409e8181020a102420881ab06d240a417092750412014a0d5c39b02a631ac0d542c98b02004c0cd817f05910b5635785ed0b7906ae0e6839b049e0d4c0d585ed05a912d61da8ce487df200c2d183691b3e40a20b5c13d02d6401c0ac42c982320ba2082c15304ea041408c860d200e0b241c742f981660be2082c55d1ad2199c337846726d2177c387879502a609d408c90070efa180c3c44013820a004c63142e9827a04e41f741058026041417484f10a1213042c5890321be31945fc8fe7188d0d4e36b84aa853b054c25a829d121205b48bf42e982b616040cd81770026041488d839b05d2497c1a980b50baa102426085fd09b2202c020847d215a3db484e8425185917f6009839b0b02066c082815b02ee446c174925f06a602d42ea8185100617f426cc1750a5613622fec39b016a01342d1836909361d0c19b831a8bab16040cd82e924be056c0bb8013020a175488d43538b02066c174925f02b6) (ReplayFast.packedGroup 6 0x1514073408d82d20232089c3870225073e2a58584839b0e7433683e0838f307c24e8b1a838b30d42508b1a838710240008497091e2c620dfc495091e309a0dec497164906ae24a849716450666208816081e70e640a38502816731848cc8c5c80871954365401387ee0fd42d54001a46a004c02180df000202cc5f080f30346066469692851999068e5998b4303462d22079c0df0af203cc0de800181be010c0d58001037e21dc09c88b9179630ec4458450837f04e4594400181be15e400080f3925633249938272800306ac02183a701be004c00080f3248e071c2cf41ab81be010c0098c75164e2f2461c80f3094a17bc632932718b9010e0218bd08157169c829865d0a3e110a021c01301be010c49580c1181e306c58b83151771010e0798b168027010c00980df015606aa0dec0f3162106ae0d5804317c502ae5d481988087160406f8043033a0a4420881688087037c009804319fa158c2c4890d104606145e3404381be06ac0098bcb030a30ec45e884101562ca2009c0130086303c60e8bb90a8e158c2c4890710822c5c055c0f3014a02aa0d5ccf905fe000409f874d069d010e0218c188347158c2d34199894a2eca0c2c3a724ad05be1bd895281e705bc0798c188303151c41f884110fe241c85140f5870208ea079c0f5233205bc00080df177230743c98563096a46e40c08c0f17f62f445c28547014a085498b91a717ce19140794181816a2ee20b7c0df02de06045b88bc724ae22fc4568c63094a0c5c674418181ea00042c0929082df03d48cc8b7101be05bc8cc81810a8e4b3c0c284a501722df498b8bb4830b4b3c2a38bcb06f6029492b8fb31172147c43f84710c8a417c5cb4181a33230ec5de8ce9094905be07a919901be05bc2a38181027212945e44181a33206049428c648303466406f8bca82df30ec61c81398a92142a07ac0df052103ce14a83810a49036e2ee819c816b303c5e89183183502165938b29161e0fc458d406d912e4da438880d8807f00fc453404d84ca09d2024c1d3009a012413a403f807e188a028d15100a1018e213806c80c31c1c386820e8003037c2c082910daa1b3407a813900020c2406d88010406018c10484090822021402082df20524ae40a3400181ea120c09c80df052215d42c08199033a066c0c280010fb210541cf8d870c3a4a7405a40018b0204e40cc80df05221b3436e800101ea06740cd818511a6102408186d90daa200421584e302e205b459283410492070c840906320fe420c8158f8f2032068c27f8061186e026c04f80f30952246209cc0f501be0a4436686d50272036c1018063067a4da42048411010a010422490292572036209cc0df052246643f58581033605dc0ce815b01be102463a816f038604e4239911a827331d40de849a81eb037c14886dd0d9a16047ad80f5027210442ba819d033606041e58801082a1d448cd84ee827303d41ab836101be0a4420984090272036c19e8203264a021209cc0df052246643f5840918ea04e40b7c2c716222ca42b185871206243486f8823046621dc593413981be0a443f58581033a31d407a9199079a056c0bb8409038606ac0de847281eb037c14886cd0dba10442ba848b08b222a436a858101ea04e41848299100104e607a80df0aea0a4436686dd0916116422d822b0b02066c2ba86cd0dba122c29f80010312067409c84ed0856200420a839f21f503d606f82910d9a1b7420884130aea122c22c840901ea4da406d80d9010a010422440f581be0a448cc87eb0aea1b3436e848b08b2116c115853f0812000436c858101ea066c63a80df0742056c1bb810302ee06240b784df037e2c441638b29076a158c7dd8b16837f31d40e181bf00ea06ac2b182cf039a071207ac58106ea066c06f82912332040c2ba858102ee062412e819d0272137c0ad82a30dd61e242d9832304120ffc0e782c716520a847278b4b01ea2d4a0e7cc75038606fc04b81ab0ac61624483890d1082208c07583d9039b341c2cb84b51942096c83641bf838631d40df81aa8387160424b849d0b2632741ef8d4d1b8e09dc6bc41bfa71e341c0ded171059d06ae24d911a82ff160428a803282fb0f748d38311097505ae34390b682b3151c04141578f2a469c2ae80cf0bbd04d62a385451bc904865d685a517bd04161b38c5c81cb055c8ad40df8512004a066cbd709f22f4a05dcc9501be048205ac53b0de20dd2000c4090001009e013837d02b102ce2a485471a5502b625084971a5102ae9bb892a812b02cc8d491a7015a199c0a34089805e180c3174083892a3dda03bc5772311017e16e938d1f7d014e1d28bce808b12841e940438fae37f2019c581006500d61ce870d081d004e0098cf8805323e458e401786f2065a009c5810336005c592802900261cec1a74029802e00a459240338956372c85640298026005c8cc9193017610242c08029045a0b1c2558dcb09be056c80e847902e205fc0bb8f970f763fec019808920da02ac02f80cc80530e6c0fa81748043159491940178b0200d40fa801300421cec01a80b5081202ec2c091990956372c00b91930f7e0e6c11684cd02ea11e40bf8dfd07964a6c09c8083027e1eec33e8029008a010c106800300a61bd43b980771ff6426c855906d20fa487402f90ed1ff901de683807709f2310461788991889))))) (q (q (q (ReplayFast.packedGroup 6 0x342c08c35015610a461d85630332037c58d8bbd0942174c61c87ef031646a48d38c2f17461c3438385b702be15141db8675004218e44334199856e003461a80ab085230ec2b18b8901be2c6c1718bbc827b06645d140ab801a30da030cbbd163646e45c4400d801a123c24b84091631003603080010332000403088cd02ee096c09e800d0156056c0df8c5f0bde446a0dfc061000202ac0c5813d119a096c00680a501ba151c2c084a5062e305c5fd81bf120502ae09e800100c2233412d800d014a151c0e58c5f172e19648dc80ab24d1072e09e800100c2233412d800d014a03742a385810ac60c5c8dc890317222e0c0dfc87f0cb2072c7ac400d8a8e2c8c59485630b1200344868b0b1046062c1278b16827b096c030800124be04f446680dd01be0f1c2a38581161e2f145db8bcb07623d642b183170cfa240c486877710fe437c4118bc708a614b422d835f037e062c5dc802303e60f645e48bb506461c3c59a804c837f037c58785470b0206745be81bf1b32028c2d4425b850a0002127c2651629071e1d2802283331ab406e928082ff04fc7ee40ab838e216a030c06101562e7c2a3800101be2c345cc8497250a12942f78baf1762096c5d5412186f60e441a681dc81570184000858102fe093c06f8b0d173202ac0908bae81572eac0528495015505fe0308bb10ac6037c5868b9902fe018406f8b991756196458680a5092e158c2a385810b12240c483887f1082207c14c417f892e46e45bd8153014a151c1598baf0fe615748d491a70b121914481887f08e2114c2ba86e9033101862c08061033501de60c8f49178d018603b80610b0204842148547035615942c4890321be037c0bf8c61083a2f1a0dec5e50bd2371203bc00100c2159427480770fb2037c0de8bc70b4e318214ecbc724d22e4a030c58100c2066a07fcbc524d22e42030c2c50aca151c2c080df035616240308903120e317c5948bcb10fe210440f829c80c30edc16280df0aca151c2c085891cb20084481867d01824e5486f82a901fe1fbc030819481ff160416285470aca1624480939501fd0aa633b817f01b20fa485a41bf855206fa162d235056f0a1c00042b3892e169a154c5470b12169c4818d4917290a8e6fd8194854316dc38687071f160c142ff412182420652030c06123510a760528659053311c407586bd08a6030433e877681ff4354924872122de19f486c8e4901824e2409380fe814f40fc13a4005814e001213bc55d234e16dc079427386f633fa132c3a524ad096e3ec8076849f15dc2dd42459b1a160a117c547115a221c851421f892a125c5a241dda4d202a49c041c3829a20248d640338e42189a000c03300022f52090c55d059900060198ce90066000458d8121186a3de461d8429186d048601980df177a2c6c0008d1b1876070c5c48121034616920e1c5632372068e24e8409183d04860c58ba2810b12843a386408067021430b8085000200cc68d840903b900ce0908085092e00cc59383890cba087c0234121810a125c0904085806602140e181a3014a02ac5f041cb8cfa11c422987768157151c05541a383860214019800103462d1a0e1c08501be2eca042c001006602140e181cb048a151c2d2818b045d09160008033010a070c0e5918318ba0c4c5ca41cb8386037c5e485470b4a072c0c58b9883972df48c28bc48387048459381a38dda169c2b28b0d03162c2a090c0df161d021606f80330a8e00040428121034610a40e18d43039611ec66641c7910616720e1c0010066037c0428121062e240c86f81c68347021400081a30385048668d81208347021406f80330a8e158c2c4890321be35048298cca8243068c5a3408581be00cc00081210852021410f82451796460c63242458a8e00cc0008085043e169406f83171206215c122818b04b50916122854704ca2df2122cd772461087e20482c6810b0004090842901be00cc2a3858b1206215c10f8085048a062c12742458b16240c42b818b0a8e0914132d1ad23062e52122c0df16fa0d9c5e4408588520212090c0df0066000468d8121164a318c2a383171206215c0c58245178d04862a381211649087e0008d1b01be00cc2a3821f0b4a096e1178b98849f14348d69183192509168d691831921021606f8084845f460c5d7421f81be00cc04241cb9a86414c66641c797c2414c5d941c39a362f8a0dfcb7d0a3a2f220bfcbc520a6317206cc6550cb22f22066c6550cb2338a019c001051e00ca041c70701b100ce20481c30a8e00cc0bf81bf010603320dfcc2d09f2311a0bfc5811ba900ce20481bf000205fc3f78409038616042c5890310ae037c25580331e42087c2a380bd038e3e7c1178f77039508be636822e843f1e542ae91a7235216dc383815f09b5071e05e821f1f3d05fe20481c7081200041f4817e846730b41f98c46845f2cbc9348b38843f087c05180a518cd087e9078b2a8397072c59880a9167d083e11c853308dd071e9088c2883870004166855d0852346c06f8bdf1726316c1898bc6800300040e18409038d07762608486804f401c01341b7836e1312073c56101cd014688b805080570b4c01541ad8fae06b207ec1dd01f9082e2bd82a882bb13cc0ae41f5877210d20eec7d703b907be3ce80e883a7037c11741d18fae11b20a4c7d9029101ce3eb807281cf) (ReplayFast.packedGroup 6 0x2df2025cb0b01522c3a012c1911711008e1f48b271872008c5e480a518ba036433b8fa5032202f2011cb270046319462e8c3904fe2f8401284990ad60db40c88b948047317461c8b2703222e543f483bf01c62f840118025831e2eba011c0c70146122492040078046001c62b802500b23182012cc1b18ba30241d28c39164e4b3c5ca81a1164e30e40128bc901b202942348be109a63182012cc0904fa31845f08b27018e0e9401288b721b245240bc8c4f024e0352012cc3917c21f848ea83a5164e4b3c5ca855b099e031c24c8ef103e60f641a38bf70646070402580972482399441e85690abe313c03686a10049012e615839b0ab630e40ba880b188a0fcc7fc847d2139001e01180070096314c619811512ba208c43b8bdb24b2154c32a81431805012e003804b004502661d381868097012c04c8059186d02660258c351636027c5d180ed186e30d458d809f174603dc5ea837f17fe0e941eb88b921be215c3f0924b0e4206345c4855702c60594716831f020e025c04e80990c8a193c32386f51b4a2fac17e81090df2076207bc09f174609f4076cbbd116206345c4409f86fe2ffc1d283d7116e43648a48c31013e2f540638179024e30dc06ac7e10a0e1cec0928024813f134c61b404b80962c8c04f8c0500b2316a04fc09f17560e940c692cf1721027e1d2837f18b61f842698bdd10ee031c0dc88b70ad2436462581790a0e1cec01281270249012e1bf911512b62574865882310ee012c04f827d17362c4497e818d16fd027e1bf911512b6432c04f8b0d161e49a40c68b0a813f0dfc88a895b21964bf49428b7d013706345cc404b8caa154c2da4007804630546078c17047e303c0258bb9000e016460c404b962e02d42698c18800f056c45a839b17f6305c58b84990caa154c13e8bd1018e099c1a180970cfa1a043428dad020e001c86c914918263064012c73b05d5001e04d809f075e126432a8553137220f4497895101da1b0488a87a1000e17241a28c110dee146427384b1025205e407c8864804700940258c59183a30ec62f8c6500460ea40c68bb08097009406a804b1872306c62b813303422c9c24c83ab0ad64d0c5f080f71792036405292570f5a143c45b867d0182436486a93892492049c390934a81ef03dc5934133983604cc0d0c18d175d04ce5938c39093230241d5856b01ee2f2406c80a51e921eb428788b711721a0c33f80c50186436486a888b10fe4e24924823908de04a4392853281ef4d0c13e8be080970354012815b0096305409988b517f6303c58b8499044a03dc5dc80a50712414c22290e112b2210420480ef084e3032099cc0f02b622d458b934317a20f0407b8bb920a6235c4a88213061503de58b934304fa2f42025c0d5004a09e46198b1b16de22dc86a80f717fe13ec00c80fb16de22dc86a837f0ade0eac3c9814f0ad64374819803b22de030c31b8c370a0e30bc939854f095a366c025884681ef03dc07dc18d174503de1728b1b16de22dc86a90d906fe270c0a7856b21ba4e24924916f018a030c2fc867f185e153c67a86fb16de22dc3c98cf50dc614644288835108e134407b813281ab009461a8c53164603540c68baa81ab317460b89d720661632012c02518762e5c62f8c65230a2ca2012c025038e035415b8c3881ab035411f8c0e81ab1e4c1d5837f04f2270c5c48b1b029a155c4588bbd16de33d407d88b71172193c32390d51126215c0b18165013206845d1815501aa2f544668c310ace37c43e38c370bf21b8c0ef852717d6203415340d587861a1c94c87c318621c8409f892b018230bc130937b03aa03545f541a186fe155c5b788b910ae059404c809d02c622dc86a90d9075603ec323864f19ea15ac0d085ad21b9071e12a8c34804b071c61a8c39181e30ec5c4855707560dfc6cd8bbd16de33d407d88b90dea191442b816302ca041c04b80251b4a2faa0e3c2b3183a302c62f81c718c90ace12a82b3056f306c59385c117290ace11f82798caa154c1d580fa84ab305c59185c11721092e9678b94847f2c5c8c28b84844b4d1c6098c4b0aa60dfc8748042822b314c62b8e61182900969bd8c2e8013469c33483710aba10e41cf81530f2e0f140048115004902b60568b4281e7152436540098fb210e407985af001105f612a87dd02f9002634c800884470ccc14b8155044616c411292e90e12092a0b0c3bd0415023e120832f047d0096004869904f205842b6808f004a08aa154c70f248a0ccc33486630352168214cc241044e04f208ac4390fb20454334912684ef12540cb422382aa16c41998222806300c4132c0930456006c488411982324cf20dac0010369096e027819484ab1f748d48713234e054c1c68cf10c7a09dc3638008847f08fc8144073872a1e5c3eb870f248a24cc3338072844708fc96241a38aba1e541cb81a2801b0a5c1e18155071e088c1ca92eb0019068e98b81a28397114c7d541a38e1e068c6b440a7812e117c05341a384820ccc31e9143258904f614b833104b209548ab413b86660a5c1e188f1267604ec09b825503ce0f92006c3330e1e4ba49c681a904aa23c2000c00d19d200340558c0f01be2ef41bd8b1b0346000412d8c35094210c409e41a3801a33a400680ab181e037c5de8b1b1876068c25241bf87560ea4658419986f60de466840ab856e)) (q (ReplayFast.packedGroup 6 0xdec052856f099e150461384ad09260fcc23788d511b623844118891099200ec1e84035800a316a00ecb7d080e2c3a002c2910ab200146078bb90cb22c5c24c80a5003a2e14934885b1082220c40f80ef08de30643f684cf181a109c360401d800a2ee458b8c0f014a126432c85590f2a054c2b78c190fda36f426791a718221bd43838c0d0b6e15341f9815f08de150446a88db10fe12b44708845126201b4261400580ce1fb4002801d226230ea00ec005177a019c58d801d17120eac86680258aa230ba00ecb1b177a081c0cc8beb13861fb42ac879502a60e7c0c68dbd234e03f45d18c2f0e1a1c1c32285b7187606fc33a836f0ad618c431c8f4921ba22dc45e856f099e030406180c521aa207c60f802503661f1424f859517fe1c843608301046900160028067003a2df458792cf07560e9401a8059176d007603387ed000a02f40258559053e2c2c24c8f9f0b2a3e8400e91310069007614f8b0b0932196402587bf0756495c45e84cf1082207c00e806d81de10bc3604005800a019a01dc2b1047100163f691a70c8a0e7c2ec818d0ab200145e58bb116523d2424c80a5117221fc23784cf046500163f691a71b7a1c3433a86390c6216dc383836f0c8a00b40c6839f02a6081c2ac83ab000a2c3c5cc8bb5177e12642b58379099e43741eb8bbb11720fcc43f803f08de03847b2400587561fb42ac837b24ae22dc45c88bd111621fc40f8005161a2e9424c80a5099e11bc1f98ba0800b4354924872121b2392406087ed04a215643ca856f099e009403e85950d82184c3c58301000a2c546008bfd014a4be2002d0d5249245bc2fc90d92712392402e8725025200ec0d28217041e02940024067883e019c61b8c63031a2eb403b8bc7164a22dc45c88bd0cb2126405290d921aa222c43f8841103e1b0411c846f01de4e2492485f50b9a109c8de86ce80cf107c61b80350756020201acbcb053e2e5a012c503224e178c33a86390b85000e13e8007073a15643ca8003186a305c5ee83a718b6081c3f680351e8a2fcc89380670dea31041bc86450cce18842a680251722054c0c68b23175617dc62f82af10c6436443f88b707a20c8c192856f099e301461381a903d6124c1f9878b063a11ac28384531cad009692181db10b2301447081a9066e1e2c2788507098e12bc625400384fa001c01282070fda000c6178c0f17aa2fac1d3806d1712063458d8ba30bee4d0c61d406d86f24d5a012cc3704fa001c012800300da3ee46318b2526862f7a040cc1917264b3c592406d84fa1fb4017806c80a330745cb8407165100be60c8b93080e2c9200ecc0d170e30b42e08b1880070094003855900a2000c267807d073a000c0168559274e06340338153224e19143ca827d012a093413a8621003a00fc017401d8ade11d42088e5480070e742ac91270cce140c116827d031a022420d824d048e09d42c884a30102141417a801d0176454c220800309322c92001d09d0006400c81d8f6d03f201747f4408984fa06341ce8559224e191428185e300fa025412682750b22025c01f8088812f0e742ac8503224e054c2f1858f012e1c6c23a86e8812f0e742819127049a09d40a986670f2a051c3858117082212e423a8540812b30345e98c2d174215ac926407d8922126458c4051800e0e742ac91270a06178c02880cf00a2001c2ac8025099e0e742ac9127049a09f4103807d023e0254248909d20423e7c1f9802901462e2a03ec55900ce09f4310839d224e091c0c98573040e140c37a8595013e08243c587410e7e025c050807d07e613d426a409f80ce025404f8411066e028403e84f526b5025604a8bd2819f133c1ff409797fa30346108b8703b62fa2028c007073a156489385030bc6009413e8051012e14d421983fe812f0e742518559224e182c281405183260e742ac91270486091c04b853500a210fc2208155073a449c33385030f2a035420585df028e033c1e1834081ab05541ce82110c22040c2ef83c30ad901460368095092201440b58c62812f01b40c98155073a156489382430cce140c3ca85950946025404b80d508fa0d041e187b306063aea04bc06d094602540aa839d0ab2449c12186670a06178c04b80d504920f0c2b6871a81ab15642818795028e090403e83f309aa13d420880a0813f05541ce91270a0611f423a87bb0dd2084430185de812f41ec846842508463d8c106908e812b2c646068407170d01b65e88be3075601b203ecc1117162c745b892ce80db2f4458892cf16fd0096003839d0ab21f6c893824d048e00942fb839d0ab21f6c28182750b22449c32284370bb20474116840d17be01b412490491f2641ec23190870b2a423403e893710460f645cf8b17018e11f47f7407da43a3fb448c86bd0d821a147e2406d8fb60e742ac8503224e199c0a3870b00da04742ec843717be15c403e8bad04ea045c1ce85030e1610dc3ca8c07164a126406380950032051425c812d25b6150423b8fc280db48a43078fca804b15643ed84370325008e2a68266800f008c1f480068047042c0038023051201b461a8bbd0cae2c6c91e802480db001c1448677004601b404b8023051219dc0c88655017a012c91f8599106e2c2a025c04b014a028c5be409d86262e4a036c06d012f2f143768191172101b632a8191017a3e9402580a5230a) (q (ReplayFast.packedGroup 6 0x162433e872109e21234033c6290dbe05cc3c44065965201945e581d31f6a125c61d40659652460c61d405780ae2f3443b88bf115a2fe45898059862e2faa02bd30f17e501561c3917880934a9c33a403f873235a40fd403da17a45aa01dc7eb055100d64028034804b1f5c0124035a34e0b2c8d4402d91d64522012c933073a475410585f306c20094731808309d5009629586670bbe1ec40d686f28047012c06c8fa4803b1cac603400b87160e245be4009870a0e2c5c0400797061cac5c6400598121cac62740038076000c1458003050a001c0018005177a2c6c6078bd5001230ec0058b89004a433a005cb1b01f607f45de4005801200145e88bb317c62c441d5928517c2002c1c88b7e80171fc42ad8b11094e2f7c2678bd7005a060c5e94005801200145dc8c1d162e08540058c1b0712197422881dd11122e1486c818d055e2e7a005cb171772129c2b780a5076a1e4c10a85590fe2166c278800b017a2e142aa9269070e077401a81c310b219144709127089a0e6437a8be705562e142aa8c11023e132c2308f8280172ee43f880a5042a056c8d391a9116a191433180c7055e143c43184931116303411d838105ea2f9a002c009000a008c005801c8047002c5e58b0f2066026a002c005003a001402583a7001200f401f8023080e2e52011c5590096002425382630046133c0248645040a1132024c06923462e1c9738b8a8047156410a83a718c61e4c5c98069004619148948bf4807f1fc4125403d842a0e9c5938b0b165215643f8855500d237243c9864502ce449c1cc8b12800b06342ad8009000a2f2c5e48b99161e0abc3f891a710c6191443f808704c613c45e384cf0a0e2efc5dd80190a9a124c97d83f3095e029c2354005801200141bd803d00aa0dec2018645234e07dc632403d8fe231940fb8bae800b156c0048b2716522c343f891a72352053c33486630ade129c2cd8b25040e023426787790eea2c4c0248005162a07ac01f8210801300f46078bbd17aa2c6c004805706562e8a02bc79106f608543f280c700ae22dc0c2405785e2157c1e28bfe8013303c0338c390fca06ec00482d717462ffc00c8e4d17d6081c61b403d807a015c5e88bb3250a2c4202bc03d0f221f9402b8bb9162e0e2410a84511112491c27e8b9f078a031c1788bfa80af019c1d3803d031a002c5e38059176e2e643f285370f9a4664278872103de135c5df403d807a2ee45e88067183606ec5cf83b300ca306201ec03d17c2015c033c32b0325015e3f281bb00120b5c5cd8bcf003239345e6820717bd00f6195803d00ae019c5e481690325019e01e83a70326019602b86b10ab612140b48b27175e30ac05280c70926399405985690031015e3f2869905cd00f65e381930fca061445b90d900aa00f405082d718c101565d783ed161900f68a49289162a00245934007800e00ee1478002806b02a46df9268800f001c1428002800f2f6c0038c57182a2f6c01a8bf101222c8201ad26d1175002e2a98098800f315460a8c3300061fac0cd80351806002c3f583a7007631643c98007042a0dec1d38325052a008c0b78b8f1172417c98a888b11360af201dc36503a22e3c0cf8bf0806b305401a8d97033900d60a48c590f261fac1d382a917862fc410a8023171e05a482f8645187e2c840529393111e221c97d840b1849008e2aa80a902ce3722005cbc32622365c6c58bf1171e094c61f400797e24c5c92282ed171d0016192829500f5000e002800316420fa40784005800630cc6298007182a2c840ce819b24320244078849917e20de4002836518b20eac1eb88b9117a222c43f8841103e002c5e1802317b60f1c06e822124be035c1c781270202300c37582fb0a620754322928704f5008e1bc836518b20eac1eb88bd103e22e444d88b7112643541cf89d10d0e09b494c85d10f861af435f8c490e42191432885f50a620b6c61f86f50ee605440118c03064a0a5426e872503d20aec10d8513022204341be80550a5d008e495813f25e5002e24c8659014a1af4360846f04720ae407580ef0d0600f42138057237d001662a8003800e000c14491470c8a001461a8bc505062f7410a819117220e1c0ee4005a28e17ac2f186750c7a18e408d83930f2a001410382830322047c0058bbd17aa30ec5c48beb185e085434383b50f2605341c39243021e215474483dd1ecd002e103811f023602f4025800b17662f2c5be8bb5177e1a1c0878f888017012c10391470c8a1fd42ac84cf00fa002c1898bcd17ae111c5e9400ba28e19145bf8b8b226a008c5854005986e0a0c0c88bc7013a2f7a001c0070006001461a8c17178a00d462d820700b22fcc60283a5064a002c6e48b908017316c02c8c05040e2fcc3ed818d234e2eac2db800b1c9a312a01ac005178a305c61a8c5f0f260eac01a820717e600ec5c880ff1bc6155442a885b10ae210445c806517ba08540b3816e80cb435486c8555040e2fcc3f683ab0f26156459192650646059c1928213042e086460281e300ca2eac0bf8c4b0ace2eac1e082510756275c26780dd184e09ec249867d05e603bc3e480570e421c8c39380d1272220e411885c50a2d01960f183c12712392409380c11c8e455c13d835900c900ee1038bf30fda2f1461a85590f2a054c6de91a718821bd438386450b6e057c591854d0756) (ReplayFast.packedGroup 6 0x460028c19000e00142c0819d06ca01e41e5858100a6074c2b08c75162e306c60b8131181e162432a89011206241c47390df103e1e8473686f50cfa4a6c9b18721029604640ff812721fa3042003c011000a05dc88d8057008e062c5858b931712125c2a38001076a3dbc32280451a2a2e4401d800680af011c5c28b17183a30642ae8d69262e19140228c16808f011c5c28c1d18320ed460d8549162e00040748c0f016a125c5dc8d150e421cac09d8bfa808f44640c58b951616011c5c8828d16fa460c5c440478a923de458540398a8a3de2017c4fb17f5004600280010a9600e40238011005e2c7c58e84f31aea1cac58a803b164900be2b18001005e074c6188bc1092e46e2017c563005e47048dc803389e6015a017c047076a00042a5815b0b0200bc2798c2f092e028c18b8d151206241c3958857108203bc03a821d00664c44681402f87321e5402385630a96056c2c08d750b0e1cac481890710ae2104034849701463494077810700ea08740199311005e023c6034033853a0aa45db4011808e00040748011162e2c6c59386ed051a2c3a008c3b50ac6004427884f700ca02d48e291b910aa125c86a8c37183e1f1419d803280cb01941b38069977a0a3460740118d620ed42b1854b194235d42c391c10d121a2c391890310ae01b403485630a96161c481885723824db4008406d97924db45de4047876a158c000854b00da30d45918c4b008e125c8dc8d15178a1cac602800d18b501b67bc8f7703562c6a023cc35020a2c8a01cc001165230ec60e8c51092e15848dc8bcb051a2ca461d800118a215842a584970b12241c420890111ce0ef4051857d18be49040608189024e00e462340118ac6152c2c3890321be32843c9814d0716011c3d281a7002101a61468c1a80cb306c1468bc880b713cc623405989f62f3a028cbd709e62f6200fc2450d7900160028bdf000a007c5fa40278002028200fc02700a2007c1d380050516381c06f857d1a0615740e98561188606dc09a8c5b095e05747dd8cad12020d2c1a48323108e114c1b5806880af125c6174051800a0e9c1e78001014215845e38c3706f6151c47e401f803e009e0028b24803f001400f8051074e074c2b0805718c1007e02883a70002160400f8561004e015e2a4837f2062316c03c8c62804f160400f8561079e340c013805380f20a42013c027201237fa028c3a700a2074c0298c6080a30e9c2c08001003e31d40298c3900a22f22029c2bf1f69014624b84a480870854089403f87561524727813909e6125c1bf856107ae330c2cf88b721aa173c6f887c70e460d42013c37f04e500964078042800b00140298025179a2c4401381d3001a15845ea8bcf24e20e9448092cf21aa2dfc27d836517c5009e58884a1079e16045d9805906f62f8c5d482ce804b014c00286b1004e00945898b1b0356151c7bb8b29079601ca012c02700a600940298027000a00fc5fc8f790a8a2fb201fc4a103a6158406f83cf0e1e00fc61d857d0a8e49c40288197121a15741a5834910460f641918935188e0dac27984af039500fe35885811ef201142a18645007d009e0298005079e160402c802716522c3c2b18464804f015c0138bf880af0f3c387800100ae15840504057879e015c322853119023de40288c3a80af0e9c0228bcb06f6175c8184053800a014c5888b27074e152443b8d9b117e2c3c456806503a5014e00284a100ae2f845e6800f17c6016c5d981d30446014c7da405b879e003c5f185491b36174c0bd83a50ac20c8c5e7812f0141015e25083a700ae2fdc2a48d9b1f6a074c5da4057874e128402b81d301be15847da857d18ea30e47bc81970b124b3c632834b069224345ca83cb10460f6419181c1188a33cc2578fab08a601a414d836b02da05c497182df24f6080402d88af253501a60e0839505b224d408386f501cd015e1d384a10b02000463a801f0ac23ed40cb837b1791009e2b18f7904da15141bd8cd2800b015c0028bf317ba31741d38b23079e30d400081ab0a8e4b3c0508b910ac20d947d98c5f06f6331c5e2872b001a3012002c0050fd6009c5899317262249145858b0f163619140904027804e2f341d383cf00022fac0508547092e4b3c2b08fb317020dec6cb8bb4804f0f3c2c09317033900162c08bf717c20e9c9878c650f26158c00283c306660a5c138801f188a33cc2a284af00d236bc7dd8b950e420d241bd80b106363eac5e4813700de114c99d81e7004d00165938c39000231d424b8005198d01a62a5850080b31f5c06d405780ae1e742c0805917e62f741388877003e22fc456806880b31e742c092b300b22f345f18271003e0c34033c15d17ad016602c8b1300ce49ac48640678b021e74138801f00cb057458e4059874e4acc43b88b7117e4354456806500b22fe2032c59f0c8a0ad437a92b30a921e741e7858104e2007c2b0815d1f6a161c24684f1188e1f1c5b0867d0e42019a02bc05717ba21dc45f88ad00ca01a60ae8c4080cb0f3c0e9829080af4c3c02b837f0a922c5460582cf092e2ffa02bd30f00ae2c445f18065062e2f52032c3a506fe3eba02bc3a500ae01a41918065056a393c37a84f110ee22dc86a8b610e421e2436c878680d30e941bf85490f3a0f3c2c091e524460bdc32288b7117e1bd486a88ad00ca158c3e38b6124ba)))) (q (q (ReplayFast.packedGroup 6 0x3012031c3b31792313c6048215070204b4755805e807b432433e8d1b17be2c9401e8c5b080a2eb201ecbc9007a2eba021c01b162500c62b081ae804f0a9408f85610062010c5d98bd709e6009a018c2a5023e2e245be8b8b014a0cfc1f1803108321e342278b868087010c5df8bbd021e13cc05181811f0203bc7c280631ef901165888045164500f609180c7076600f202fc14f00bd02060308c4280f701ec62e407d8a8e316c13b8bde801f2fcc0078bf680f701846204047808e3eea03ccc1100c2306a03bcc0f17a2056460b407597122dfc5cb8159172101565ec8b8d189630f402a8bc0804b2f5c5ec8bdd17c213cc2b08024803b20141a08249003a1d4a024c4f3009100962a9802480cf0e6c033406d80da000a039c001186101c667e8002800f0a94003406782a6055a011c3830a8a043c2b280230b0d007e32c8495003d01966d88dc100c324f40ae4059892e016202fc29506aa452202dd0d921aa11749c4405588964b5402a405986e6162202bc88b260a417a029c4fb21a207ca026c389016d012e009846e809315140ae84af0191011e02d8c508077053c2c3890121b2240c1db8ca11b5e39249c481a70c6617e439184d10a4e3eac04584568057158403b401b8036160402c819a804f011c0e740239b6e240a00dc2a5000e0a14152800704fa0a9400380010b0201b400d8c7501d215842c48903121a437c41180230316019c02b837f027203cc1eb8053074a496402f402398ea01b400080e90ac2162448188570cee160405e819d00c200ec1f48022803701b4152800724be000401383c702aa16041cc870f00ca00640d185310ac2006c25b833d00e20124026827503ca347c015930a80930a9400382690452089c1108001004e0f1c19e82830142012c63a85891206243486f8049104604f4033805706fe1e9c1eb83a500bf2ffc0668c0480af30e462e8b270bde2f22025c35b06d21c3c97f805680930a94003822106b60da4024804a80a7014c5e5405786d235a4298852900be0622029cc3b0b4e3192017c02f1839012e0258b0b12262c9a025c05310ae47144898bc8809313342798cf31716015c58e401d803a318a013c027054a0a140034027854a001c06e8049004e158426682a5000e16042888d031e66401492f804b03160e5c036858b121a208c13e829900e212dc7b88fa101c22c5c1278b0e8097160464085871206215c0ce827f017a3e840258b1b171246b45de40718406082498f406585060672029c0531729012601382a5000e16040328283100e201406e8581050613341cc819d04fa0f1c0aa891100e20cc425b827505821df416890f904d614c4024929a80e3244403984cd003612dc038804c80e70a5c12c81ec80bf0e6402f406d83560712032c7970f2a1ff202cc2a50506001a013c2a5000e0a0c0134025892a0092003c007051e00140068059000e0194036406989e630ba032c07306761604151807500ca0ee414b807880cb01d403490d912020574032407597562c345d78141176101ce68d85812596158426682a300e601a486c890102ba01d46798c41080a2c72039c581054615845d58b0d175e174c1448b9880db001c02c800d000a01cc036828f065e0ee414b8bad00f301e4480815d18822c749a18c4680f3436421e9289165101b60038d1b00d901de62d9271186d01b60028059000e01cc03b806d001901d62c3858b0a9201d2036c06d120243645d69289164901de2c0817d032901ce002800d00b201cc03b406580ca2e9203bcbad00d24364480815d00c901d662e84a1164d01ce0028059000e01bc006806d120243640348bac80df160412d406d82ba15842668d030b0e15246224069a292048c58a40678b02305c5dc8c1b0a9219044ad88ad19f6161a032cc01268e311a02cc0050369014625085a48083087c0564031891e14e2006cbcd000e2f7c002800d1736346c5f1833b00022f649a38bcf07720a5c21e890100cd00365cd800117aa2f642b28bdd067649c448090d922922f3c1dc8297087a2f8c21685650512003200ac565001b2c445ee8bb30ba62f82003d235000b001c5e68015000a001c5ef804100022c445f18bdd17aa04c40068be1230a44ba006cbd90ac22c446fd8f6f16fe191402880a3045e00c44b2800d00b101060038015051201045ef4047a2424712002c0471a36011c003800500f23402023c007002a2f54588849703162dfc5f1856323720a345d9403196222dfc8e08bb2802b001c0028bd08017152c0054007800e001400a828917cd0056002800717ce00540c58beb17e62ed41898b80802b001c002828f17cd0046481815c8017128446f4007800e0a240084007800e01e4008838d031600543ee83e700622c8c5938b0b161e19043c8800b029a08544ac895b12ba2234865823726d606c40838fa905b22c5414983ad116500c60088007002a1f7403c80410316011c5e48b9518ba0c4c61c401580220ce400380bf0d42492c008804103160e3400a80ab0061015e5df88b11881014e5be80851721011e62d8bc711622e4a00ac0bf0d420e343cb8155052e07d40f8904f012608ac48880151f7d01061c6857f07961e5c21493310fc601ac05f82010d420994312844903920f8c072933700820ca2022cb1b008a2c2a018c60707960554018404586262c3a01dc0ff1869) (ReplayFast.packedGroup 6 0x9c003800500162f441bc800917c60eac008c5450ac6171a006cb110017002c147801280170044006800b000e001400b854b07b63de461a4017972200e45c54011801a001c0028b0b163a004400ac001163d004e67c800d800e062c003800d00160ed42b180050002028400980610002028400b8c108027001c002800b001a004c00a800101420ed42b18071003e005c60d8c0f005a2ee482f8903042a0e040528fb6802f01c41bc8033002d005600680070026002c00280710ac6007c6cb8c1b002a30e200fcc371832005624b80168027002c2b18007000a01dc036837904da007c00b400d800e062c013800b076a158c0038005162e0de458e80710b8d002e0058007001a0012008c01124850036006800900022e5c61d8b2900620162006c0090a96151c643400b8012000400c85610bae001c002800b06f20e9c00480468017056c0bb80092235001e0038b9b12aa001c009800d0042002c00a8ba323062e6200ac013000e0034010800b174600545d78b99062e085405283811206015c5d6400b80162e8c18b890d104621dc1468b9e80172ebc1da81d30bb6037c2b187930aba0bbc6cb8817039a002c6578cbb196a1bd47dd925d092e12bc024834906f22404423845f193e185429e4021800e00ea006cb0d000f0084003800101d2008c012800c8047000402080e8800f008400080e9000e2c745898061164d00860008021000e00ac01180370b7e01040394037801a2f541ed8b7e80472c7458f8b1300462c2a010c0010aca053c009801900e200ac3c983b7007a01045ea8bd713562f7c24b831709e612bc0b4905f1cb23454010803712063eac2f886450c6a1c8c02e80c3025621fc04380a70095010603885bf00d21d9201ec07100560edc00080190f26001c2b2814f163a2c9458d8b111626057427984af1b2e417c4a48903047a3eac587864504ae222c04380a701e900ae0048c3b17c616fc594401380262eac009802b00762e6c2ed8f78807700245d8402b80262c32012cbd700c22f8200fc5451881004e2b2814f0002007c012800d0082004c3c8879d0a920e1407485891202240c86f87a50f4e1bf437c802b076e345472c805b034e17e4319803b0a2e0fac193402b801a002469683eb1a7d004e0158bd5001a00041ed8013003231c2009c317120243649c48041076e151c01080c3018a396468a85f9001a0f6c3c98565029e0024391805b025613447d5845517be2f845ee89ab00ea0b0c1cf855d00ee1fbc2818bd70dea004c024402b80122f8a012c5bf004a4d0c61a40258b7e002461d401f962200245948b2302b22c6a004c01b0011002e0158b56801300f4004800b003e00140128beb16264a141408bb4807b007c012800b000a034c5fb40258036002c5f98009004a002c13e8029976a2c4c2f78bea801300240058be6804b002c002801e80170094005402389e6008a012c01f00524c3c00f8025007a014402785490052002402a80a1015e19f402f804d18821bfc18c8cc3180a0e9c09f925f17b901362a484a10099017e2a48bbf0dfe0c646618bb7074e04fc92f8bb280ab15840308bbf0ba63102028c04f004a007c0148365007a15240048581161e2c8c0bd8d9b064a0e9c58a92591621013e027801f00520d9462e801f00520d9401e8025179217bc61c4025803e00a498781d30ac200940308c2f07d63102012c01f00524c3c014801f06ca037c0e98561007a0de463a8c5d187209dc13e8024809f00a400f8365164d00ce0198fba807b000401e40458ba62ee201ec009003e028401483650ac24c3c0328c0f07d6306a016c001014205742c48b53092e368a014c009005233e2008c857002100a600f8029001206ec60c837918b6002460c8b25000230dc05085ef0ac22f1c13e807c805300a4630808103a500ae6d485bf194900a6630800918322c945e39285186d009e0008018803f002491a400b99f200261418009009e002c0028954802b006c5da8beb173a1084589400b804e002400a81d719023e6433e800b1a3610a40b08b8917222e345c58b7d0ac213cc00f4027801200540eb800b172500560378008801700243ee8d1b077e056c005842912c24cb4035816100da02f410080450c4a06f43868dc50c8a179c013805500e5002e004815b0fba346c005800100e6074c02a400b854a056c08f83830b02133468185110056408c481810f0052215c9188c2e80130a2400a818b1a36002c0048bdd16fe2ecc4588b1080130054002800b007a0054002800b005a006c00487911916195c320821512a2014491e84a10ba6013429185610cfa4e745c6902d0e9a2e0a028cb0b26f62c72016c01b0012346c5e28b911646053410a87911a36471442a8c5b273a1f8c9968c04801700540028d1b18ba2f245f08b95164e053410a838100160b8c8e280c10a42158442a8911189e4e7409f8c08802b00b43f18d1b175a00540288c5b080a2c92028cc5d164e31d4028403d96fa4dec5df402d807a0efc10085c525ca10a400d8d1b0106017c5da8bf7173a2fcc5f7802d17c9017e0a290c90cfa017c5d78ba700c22e9202fcd1b00c6017c5e28405161d017e1c28791076615940a78d1b077e085402f86570c8209bc4a889591126157c9ce881f04be032c0f086ba81072f745cd8be1179e2f645d9802d805a190202fcc4b00be)) (q (ReplayFast.packedGroup 4 0x42005d257001a0f5a004c01f0016001c004801b000a004c140816900e2005c25280b91769005e24b849d0816307a009c005186e151c24b84a505022f1a004c00700020064005801f003601b400480130a8e2fac0298bfe80270eac2b1801b1a2a1cac60282c317c90026036801f0016006c004801700e202e2004c0130046002c00d80050012007200bc02917e500261e783c10011004e00583cf246900260048581100a46a401a85b90442019a005c00b050a0012005c01b000a002c1418be6801700140058283182d002e01080070002006400f80170016062c004802f0026303a005c00100320e7c2ae8795003e006c0a98005004a0eec3f78d992352002c1504025973e4d1c5fd40178042001c036839f0f2a007c00b8023031600141e0801b181e2ee418b83810cb2240c483888b103e0ab435e857d01ba084c33e825d00fd008e06b8004803b000400c801f003600242c0801d03162eb49a38c06804300141418c18803f002400f8bb1080200240028021050a317a010c0091876001c00285ef04fa2f2a00fc177002f16040cd801585060012009c871062d004600d807917cd00361bc8bb4800f00141418006801709fc0024007802a2c5c58e80091652010c1d5837900210016002800b0012003401b8be2800b002c5eb80070316) (q (ReplayFast.packedGroup 3 0x2fac00c9285007d001600582870009003600f8007001e003400885490172125c0398007003e003c00680110a9202e424b800b0d6215241d58563000a09444e18bbd24ae33d42cf8df1116e1bf437c864d0e4e435428b83270f8d004600f83ab0012001c5e49257117e22b418b8c38801b0024006800101d100360058005050e0032007c0050502002e004801f003600441d5800f002e002c45c90df002631747f38c40801f006c0074017800e074c0048017094201ea00bc0110012007c009813918b9004e00f83ab0012158c0038c7505850046003801f0ac6002400880151836011460b4011800a09fc0e9800d8012) (ReplayFast.packedGroup 0 0x3002a33e400f8009003600345fb800517ce002c35880070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33725 : (runProg 6 (evenMask 217) (s33725,get4 s33725 0) p33725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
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
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h99 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,Z7150,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4179 u60 60),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z4995 u12 12) u76 76) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2603 113),Z5853,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3505,Z7707,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 Z1231 88),Z4494,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5158 u102 102) u106 106),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2791,Z6196,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z4719,Z1388,Z1388⟩,⟨(R (R Z2267 u12 12) u60 60),Z5510,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2966,Z6541,Z2966,Z2966⟩⟩,⟨⟨(R u80 Z756 80),(R Z4006 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z5669 u60 60),Z2435,Z2435⟩,⟨Z3098,Z6907,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R Z7271 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z4238,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1831,Z1831⟩,⟨(R u84 Z2663 84),Z5964,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z261,Z3575,(R Z7758 u64 64),Z261⟩,⟨(R u93 Z1299 93),Z4550,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2050,Z5253,Z2050,Z2050⟩,⟨(R u103 Z2827 103),Z6272,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3811,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1412,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z5545,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,(R Z6626 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4051 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,(R (R Z4927 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u49 Z2493 49),Z5716,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3179 u64 64),(R Z7021 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7490,(R u65 Z63 65)⟩,⟨(R u88 Z1124 88),Z4355,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u99 Z1853 99),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2720 113),Z6040,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3619,Z7835,Z300⟩,⟨Z1336,(R Z4614 u102 102),Z1336,Z1336⟩,⟨Z2156,Z5303,Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),Z6384,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z3850,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1462 u76 76),(R Z4815 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2328 109),(R Z5584 u60 60),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z6681,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4083 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z5748,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3229,Z7064,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R Z7560 u64 64),(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),Z4414,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1936,Z1936⟩,⟨Z2757,Z6128,Z2757,Z2757⟩⟩,⟨⟨Z354,Z3710,Z354,Z354⟩,⟨Z1358,Z4679,Z1358,Z1358⟩,⟨Z2225,(R Z5451 u60 60),Z2225,Z2225⟩,⟨Z2893,Z6444,Z2893,Z2893⟩⟩,⟨⟨(R Z693 u16 16),Z3881,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4865 u60 60) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z5638,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3082,(R Z6817 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4114 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1648 80),(R (R Z4977 u12 12) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),Z5788,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3296,Z7102,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7159,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4187,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5000 u12 12) u76 76),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5864,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z7714,(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4510,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5173 u106 106),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2802,Z6218,Z2802,Z2802⟩⟩,⟨⟨Z465,Z3762,Z465,Z465⟩,⟨Z1396,Z4731,Z1396,Z1396⟩,⟨Z2276,Z5522,Z2276,Z2276⟩,⟨Z2976,Z6552,Z2976,Z2976⟩⟩,⟨⟨Z776,(R (R Z4015 u72 72) u102 102),Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5676 u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3102,Z6913,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7324,Z35⟩,⟨(R u93 Z1083 93),Z4250,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R (R Z5018 u12 12) u60 60) u76 76),Z1835,Z1835⟩,⟨(R u84 Z2672 84),Z5988,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z267,Z3586,Z7799,Z267⟩,⟨Z1310,(R Z4578 u60 60),Z1310,Z1310⟩,⟨Z2073,(R (R Z5278 u102 102) u106 106),Z2073,Z2073⟩,⟨Z2831,(R Z6290 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z524,Z3821,Z524,Z524⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z4750 u12 12) u72 72) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R Z5555 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,Z6640,Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4063 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R (R Z5722 u60 60) u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3183,Z7040,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R Z7521 u64 64),(R u65 Z67 65)⟩,⟨(R u88 Z1135 88),Z4366,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,(R (R Z5042 u12 12) u76 76),Z1857,Z1857⟩,⟨Z2737,Z6070,Z2737,Z2737⟩⟩,⟨⟨Z314,Z3639,(R Z7848 u64 64),Z314⟩,⟨Z1343,(R Z4651 u106 106),Z1343,Z1343⟩,⟨Z2161,Z5426,Z2161,Z2161⟩,⟨Z2871,(R Z6398 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z563 u76 76),Z3857,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R Z4825 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5603,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,(R Z6685 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z5756 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3237,Z7085,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R Z7587 u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1177 88),(R Z4442 u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1943,Z5096,Z1943,Z1943⟩,⟨Z2771,Z6146,Z2771,Z2771⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3718,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1363,Z4691,Z1363,Z1363⟩,⟨(R u99 Z2232 99),Z5471,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2927 113),Z6504,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z708 80),Z3955,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),(R (R Z4872 u72 72) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z5646,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3086,Z6860,Z3086,Z3086⟩⟩,⟨⟨(R u84 Z970 84),Z4122,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4981 u12 12) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2556 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3300,Z7118,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R Z7166 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1039 84),Z4210,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5874,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3534,Z7725,(R u65 Z227 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4530,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2042,(R Z5190 u60 60),Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z6238,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z479,Z3769,Z479,Z479⟩,⟨Z1403,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1403,Z1403⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5529 u60 60),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2987,(R Z6567 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z819 80),(R Z4030 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1529 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2476 80),Z5700,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6987,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7361 u64 64),(R u1 Z39 1)⟩,⟨Z1102,Z4322,Z1102,Z1102⟩,⟨(R u99 Z1845 99),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2681,Z6004,Z2681,Z2681⟩⟩,⟨⟨Z272,Z3595,(R Z7807 u64 64),Z272⟩,⟨Z1321,(R (R Z4594 u102 102) u106 106),Z1321,Z1321⟩,⟨(R u45 Z2090 45),(R Z5284 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨(R Z534 u12 12),Z3827,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 Z1441 84),(R Z4767 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),(R Z5574 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3023 u60 60),(R Z6651 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z883,(R (R Z4070 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R Z5734 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3201,(R Z7052 u64 64),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3428,Z7540,(R u65 Z71 65)⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1870,(R (R Z5046 u12 12) u76 76),Z1870,Z1870⟩,⟨Z2746,(R Z6098 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z326 u39 39),Z3671,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1349,(R Z4659 u106 106),Z1349,Z1349⟩,⟨Z2205,(R Z5434 u102 102),Z2205,Z2205⟩,⟨Z2877,Z6412,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3873,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z4850 u72 72) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),(R Z5614 u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3047,(R Z6700 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z929,(R (R Z4101 u12 12) u76 76),Z929,Z929⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4968 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R Z5760 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3260,Z7091,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3491,(R Z7611 u64 64),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1181 88),(R Z4458 u60 60),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z5109,Z1948,Z1948⟩,⟨(R Z2781 u102 102),(R Z6168 u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z406,Z3729,Z406,Z406⟩,⟨Z1374,Z4702,Z1374,Z1374⟩,⟨Z2242,(R (R Z5478 u60 60) u102 102),Z2242,Z2242⟩,⟨(R u113 Z2939 113),Z6520,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z3979 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z4886 u60 60) u72 72) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z5651 u60 60),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3090,(R Z6868 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z988,Z4146,Z988,Z988⟩,⟨Z1712,(R (R Z4986 u12 12) u76 76),Z1712,Z1712⟩,⟨Z2575,(R Z5807 u102 102),Z2575,Z2575⟩,⟨Z3304,Z7129,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7240,(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),(R Z4219 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R (R Z5009 u12 12) u60 60) u76 76),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2651 u20 20),Z5954,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z249,Z3542,(R Z7732 u64 64),Z249⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,Z5229,Z2046,Z2046⟩,⟨Z2818,Z6252,Z2818,Z2818⟩⟩,⟨⟨Z502,Z3794,Z502,Z502⟩,⟨Z1408,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R Z5535 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2995 u106 106),Z6612,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4043 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1533 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2481 80),Z5707,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7011,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7374,(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),Z4346,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u99 Z1849 99),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2708 113),Z6020,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3615,(R Z7816 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨Z1328,(R Z4603 u102 102),Z1328,Z1328⟩,⟨(R (R Z2133 u97 97) u106 106),Z5299,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2852,Z6370,Z2852,Z2852⟩⟩,⟨⟨Z551,Z3843,Z551,Z551⟩,⟨(R u84 Z1450 84),(R Z4809 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R Z5578 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,Z6664,Z3030,Z3030⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4077 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z5742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3207,Z7058,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7544,(R u1 Z90 1)⟩,⟨Z1165,Z4399,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5050 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z6114,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3677,Z343,Z343⟩,⟨Z1354,(R Z4670 u106 106),Z1354,Z1354⟩,⟨(R u99 Z2217 99),(R Z5440 u60 60),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u88 Z2884 88),Z6428,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3877,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z4857 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5621 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,(R Z6778 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z954,(R (R Z4106 u12 12) u76 76),Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4973 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z5784,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3292,Z7097,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3498,(R Z7631 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨Z1193,Z4470,Z1193,Z1193⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5128,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2785 u102 102),Z6182,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z429,Z3735,Z429,Z429⟩,⟨Z1380,(R Z4711 u60 60),Z1380,Z1380⟩,⟨Z2253,(R Z5500 u60 60),Z2253,Z2253⟩,⟨Z2953,Z6528,Z2953,Z2953⟩⟩,⟨⟨(R Z745 u16 16),(R Z3991 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4899 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z5663 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3094,(R Z6882 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z4163 u106 106),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1735,(R (R Z4990 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R (R Z5840 u60 60) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3308,(R Z7136 u64 64),Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3314,(R Z7151 u64 64),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4182,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z4997 u12 12) u76 76),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5856,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3506,Z7708,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4498,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5159 u102 102),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2792,Z6208,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z4723 u60 60),Z1389,Z1389⟩,⟨(R (R Z2268 u12 12) u60 60),Z5516,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2968 u60 60),Z6543,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4007 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),Z5670,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3099,Z6909,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R Z7277 u64 64),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z4239,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5015 u12 12) u76 76),Z1832,Z1832⟩,⟨Z2665,Z5968,Z2665,Z2665⟩⟩,⟨⟨Z262,Z3581,Z7761,Z262⟩,⟨Z1304,(R Z4563 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2061 103),Z5263,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2828,Z6280,Z2828,Z2828⟩⟩,⟨⟨(R Z510 u106 106),Z3813,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1413,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z5550,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3011,(R Z6628 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4054 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R (R Z5718 u102 102) u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3180 u64 64),Z7029,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,Z7493,(R u65 Z64 65)⟩,⟨(R u88 Z1125 88),(R Z4358 u60 60),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u99 Z1854 99),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u106 106),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2731,Z6048,Z2731,Z2731⟩⟩,⟨⟨Z302,Z3620,(R Z7836 u64 64),Z302⟩,⟨Z1337,(R Z4615 u102 102),Z1337,Z1337⟩,⟨Z2157,(R Z5304 u60 60),Z2157,Z2157⟩,⟨Z2867,Z6388,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),Z3852,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z4817 u72 72) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z5586,Z2329,Z2329⟩,⟨Z3035,Z6682,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5750 u60 60),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R Z3233 u64 64),(R Z7067 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7580,(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),Z4418,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R (R (R Z5055 u12 12) u60 60) u76 76),Z1937,Z1937⟩,⟨Z2762,Z6132,Z2762,Z2762⟩⟩,⟨⟨Z357,Z3712,Z357,Z357⟩,⟨Z1359,(R Z4683 u60 60),Z1359,Z1359⟩,⟨(R u99 Z2229 99),Z5452,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u49 Z2895 49),(R Z6446 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z694 u16 16),Z3882,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4866 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z5643,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3083,(R Z6838 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4115 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4978 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2553 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3297,Z7103,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3320,Z7161,(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4194,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5001 u12 12) u76 76),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2614 113),Z5865,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3528,Z7715,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4518 u102 102),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u103 Z2027 103),(R Z5176 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2805,Z6224,Z2805,Z2805⟩⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,⟨Z1400,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1400,Z1400⟩,⟨Z2285,(R Z5523 u102 102),Z2285,Z2285⟩,⟨Z2979,Z6556,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4022 u72 72) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5679 u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3103,Z6951,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,Z7345,(R u1 Z36 1)⟩,⟨Z1091,Z4251,Z1091,Z1091⟩,⟨Z1836,(R (R Z5019 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u84 Z2673 84),Z5992,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z268,Z3589,Z7801,Z268⟩,⟨Z1315,Z4582,Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5279 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2832 103),(R Z6291 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z525,Z3823,Z525,Z525⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4754 u72 72),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z5557 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6644,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4065 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),(R Z5724 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3195,Z7043,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z7523,(R u65 Z68 65)⟩,⟨(R u88 Z1136 88),Z4367,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1858,(R (R Z5043 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2742,Z6080,Z2742,Z2742⟩⟩,⟨⟨Z317,Z3641,Z317,Z317⟩,⟨Z1345,(R Z4654 u106 106),Z1345,Z1345⟩,⟨Z2162,(R Z5428 u60 60),Z2162,Z2162⟩,⟨(R u88 Z2873 88),(R Z6400 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,⟨(R u29 Z1472 29),(R Z4827 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),(R Z5605 u60 60),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,(R Z6688 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1595 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R Z5757 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3242,Z7087,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1178 88),Z4447,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1945,Z5097,Z1945,Z1945⟩,⟨Z2773,Z6148,Z2773,Z2773⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3719,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1368,Z4694,Z1368,Z1368⟩,⟨(R u99 Z2233 99),Z5472,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2928 113),Z6508,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4873 u60 60) u72 72) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R Z5647 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3087,Z6861,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z971 84),Z4130,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5802 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3301,Z7120,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7168,(R u65 Z19 65)⟩,⟨Z1042,Z4211,Z1042,Z1042⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5006 u12 12) u76 76),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2628,Z5926,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R Z7726 u64 64),(R u65 Z232 65)⟩,⟨Z1254,Z4531,Z1254,Z1254⟩,⟨Z2043,Z5192,Z2043,Z2043⟩,⟨(R Z2813 u39 39),Z6240,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z481 u12 12),Z3773,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1404,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u106 106),Z5531,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2990,(R Z6568 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4035 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z4918 u12 12) u60 60) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),Z5701,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6991 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,Z7370,(R u1 Z40 1)⟩,⟨Z1114,Z4326,Z1114,Z1114⟩,⟨(R u99 Z1846 99),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2682 49),Z6008,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3596,Z7810,Z281⟩,⟨Z1322,(R Z4598 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z5293 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z6358,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),Z3829,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1443,(R Z4799 u72 72),Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z5575,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,(R Z6652 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z900,(R (R Z4071 u12 12) u76 76),Z900,Z900⟩,⟨(R u29 Z1567 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z5735 u60 60) u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,Z7054,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z87,Z3430,Z7541,Z87⟩,⟨Z1160,(R Z4386 u102 102),Z1160,Z1160⟩,⟨Z1871,(R (R Z5047 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2747,(R Z6100 u64 64),Z2747,Z2747⟩⟩,⟨⟨Z340,Z3672,Z340,Z340⟩,⟨Z1350,(R (R Z4663 u60 60) u106 106),Z1350,Z1350⟩,⟨(R Z2210 u35 35),(R Z5436 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u88 Z2879 88),Z6418,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3874,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z4852 u72 72) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5615,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,Z6704,Z3048,Z3048⟩⟩,⟨⟨Z934,(R (R Z4102 u12 12) u76 76),Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4969 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z5771 u60 60) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3261,Z7093,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3493,(R Z7617 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1184 88),(R Z4459 u60 60),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1950,Z5121,Z1950,Z1950⟩,⟨Z2782,Z6170,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),Z3730,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,Z4706,Z1375,Z1375⟩,⟨Z2243,(R (R Z5491 u60 60) u106 106),Z2243,Z2243⟩,⟨Z2942,Z6522,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z713 80),(R Z3982 u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1498 93),(R (R Z4887 u72 72) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z5653,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3091,(R Z6873 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4151,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1723,(R (R Z4987 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z5809 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3305,Z7131,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R Z7247 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R Z4226 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,(R (R Z5010 u12 12) u76 76),Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z5956,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z251,Z3564,Z7741,Z251⟩,⟨(R u93 Z1287 93),Z4539,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z5237,Z2047,Z2047⟩,⟨(R u103 Z2819 103),Z6256,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z506 u76 76),Z3797,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z5537,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2996 u106 106),Z6616,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4046 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2482,(R Z5708 u102 102),Z2482,Z2482⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7013,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R Z7376 u64 64),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),Z4347,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u99 Z1850 99),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2713 113),Z6024,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3616,(R Z7817 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1329,(R Z4606 u102 102),Z1329,Z1329⟩,⟨Z2150,(R Z5300 u60 60),Z2150,Z2150⟩,⟨(R (R Z2862 u24 24) u64 64),Z6372,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z3845,Z555,Z555⟩,⟨Z1452,(R (R Z4810 u60 60) u72 72),Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z5579,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z6668,Z3031,Z3031⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4078 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z5743,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3208,Z7060,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7545 u64 64),(R u1 Z91 1)⟩,⟨Z1167,Z4402,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2751,Z6116,Z2751,Z2751⟩⟩,⟨⟨(R u103 Z344 103),Z3679,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,(R Z4671 u106 106),Z1355,Z1355⟩,⟨(R u99 Z2220 99),Z5441,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u88 Z2885 88),Z6432,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z4858 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z5623 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3079,Z6798,Z3079,Z3079⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4107 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4974 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z5785,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3293,Z7099,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3500,(R Z7696 u64 64),(R Z164 u20 20)⟩,⟨Z1200,Z4474,Z1200,Z1200⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5142,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R Z2786 u102 102),Z6184,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z4714,Z1381,Z1381⟩,⟨(R Z2264 u12 12),Z5501,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2963,(R Z6530 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R Z747 u16 16),(R Z3994 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5665 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3095,Z6890,Z3095,Z3095⟩⟩,⟨⟨(R u84 Z1023 84),Z4170,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1736,(R (R Z4991 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R Z5842 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3310,Z7145,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3315,(R Z7157 u64 64),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4183,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z4998 u12 12) u76 76),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2605 113),Z5858,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3521,Z7709,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4503 u60 60),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5160 u102 102),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2794,Z6212,Z2794,Z2794⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨Z1394,(R Z4727 u60 60),Z1394,Z1394⟩,⟨Z2273,(R Z5518 u60 60),Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z6544,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4011 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),Z5671,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3100,Z6911,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7285,(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z4246,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R Z5016 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u84 Z2669 84),Z5976,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z263,Z3582,(R Z7767 u64 64),Z263⟩,⟨Z1307,Z4574,Z1307,Z1307⟩,⟨(R u103 Z2062 103),(R Z5265 u60 60),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2829 103),Z6284,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3818,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1414,(R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2310 45),(R (R Z5552 u102 102) u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3012,Z6632,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4055 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R (R (R Z4930 u12 12) u76 76) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),(R Z5720 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3181 u64 64),(R Z7030 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R Z7500 u64 64),(R u65 Z65 65)⟩,⟨(R u88 Z1133 88),(R Z4359 u60 60),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1855,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1855,Z1855⟩,⟨Z2734,Z6052,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3633,Z7844,Z305⟩,⟨Z1341,(R Z4618 u102 102),Z1341,Z1341⟩,⟨Z2158,Z5305,Z2158,Z2158⟩,⟨Z2868,Z6392,Z2868,Z2868⟩⟩,⟨⟨(R Z561 u76 76),Z3854,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R Z4822 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z5588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z6683,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z5752,Z2522,Z2522⟩,⟨(R Z3234 u64 64),Z7082,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7583,(R u65 Z116 65)⟩,⟨(R Z1173 u24 24),Z4422,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1939,(R (R Z5056 u12 12) u76 76),Z1939,Z1939⟩,⟨Z2764,Z6138,Z2764,Z2764⟩⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,⟨Z1360,Z4686,Z1360,Z1360⟩,⟨(R u99 Z2230 99),Z5463,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u49 Z2908 49),(R Z6448 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z695 u16 16),Z3885,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R Z4867 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z5644 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3084,(R Z6847 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4118 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u88 Z1650 88),(R (R Z4979 u12 12) u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2554 113),(R (R (R Z5799 u60 60) u102 102) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3298,Z7105,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R Z7162 u64 64),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4199,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5002 u12 12) u76 76),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z5866 u60 60),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R Z7717 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1242 88),(R Z4519 u102 102),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2030,(R Z5180 u60 60),Z2030,Z2030⟩,⟨(R Z2808 u39 39),Z6228,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z469,Z3764,Z469,Z469⟩,⟨Z1401,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1401,Z1401⟩,⟨(R Z2289 u106 106),Z5526,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2983,Z6564,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4023 u72 72) u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5693,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3104,Z6960,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z7352 u64 64),(R u1 Z37 1)⟩,⟨Z1095,Z4314,Z1095,Z1095⟩,⟨Z1837,(R (R Z5020 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u84 Z2674 84),Z5998,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z269,Z3591,(R Z7802 u64 64),Z269⟩,⟨Z1316,Z4583,Z1316,Z1316⟩,⟨Z2083,(R Z5280 u102 102),Z2083,Z2083⟩,⟨(R u103 Z2833 103),(R Z6292 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,Z3825,Z531,Z531⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4758 u72 72),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R Z5558 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u60 60),Z6648,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4066 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R Z4934 u12 12) u60 60) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z5732 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3196,Z7045,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R Z7530 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1137 88),Z4374,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1859,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1859,Z1859⟩,⟨Z2743,Z6084,Z2743,Z2743⟩⟩,⟨⟨(R Z322 u39 39),Z3665,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1347,(R Z4655 u106 106),Z1347,Z1347⟩,⟨Z2189,Z5430,Z2189,Z2189⟩,⟨(R u88 Z2875 88),Z6406,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3866,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z4846 u60 60) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R Z5608 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z6692,Z3044,Z3044⟩⟩,⟨⟨Z926,(R (R Z4098 u12 12) u76 76),Z926,Z926⟩,⟨Z1604,(R (R Z4966 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R (R Z5758 u60 60) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3258,Z7089,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3488,Z7605,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1179 88),Z4450,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,Z5098,Z1946,Z1946⟩,⟨Z2775,Z6152,Z2775,Z2775⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3724,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1369,Z4695,Z1369,Z1369⟩,⟨(R u99 Z2235 99),(R Z5475 u102 102),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2933 113),Z6512,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1495 93),(R (R Z4874 u72 72) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5648,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3088,(R Z6862 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z979,Z4134,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3302,Z7122,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7180,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5007 u12 12) u76 76),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2649 u60 60),Z5938,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z244,Z3538,(R Z7729 u64 64),Z244⟩,⟨(R u29 Z1255 29),Z4534,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5217,Z2044,Z2044⟩,⟨Z2815,Z6244,Z2815,Z2815⟩⟩,⟨⟨(R Z483 u12 12),Z3774,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1406,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u106 106),Z5532,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z2993 u106 106),Z6604,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4038 u60 60) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2479 80),(R Z5702 u60 60),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6993,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,Z7371,(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),(R Z4334 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u99 Z1847 99),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2693 49),Z6012,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z3613,(R Z7811 u64 64),Z290⟩,⟨Z1323,(R Z4599 u102 102),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z5295 u60 60) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z6360,Z2843,Z2843⟩⟩,⟨⟨(R Z537 u12 12),Z3830,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u84 Z1444 84),(R Z4803 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),Z5576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,Z6656,Z3028,Z3028⟩⟩,⟨⟨Z901,(R (R Z4074 u12 12) u76 76),Z901,Z901⟩,⟨(R u29 Z1568 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z5737 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3205,Z7055,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7542,Z88⟩,⟨Z1161,(R Z4387 u102 102),Z1161,Z1161⟩,⟨(R u45 Z1879 45),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,Z6106,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),Z3674,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1351,(R Z4666 u106 106),Z1351,Z1351⟩,⟨(R Z2211 u35 35),Z5438,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u88 Z2881 88),Z6420,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3875,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z4855 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z5616,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,(R Z6708 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z936,(R (R Z4103 u12 12) u76 76),Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4970 u12 12) u76 76) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z5778,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,(R Z7094 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7625,Z141⟩,⟨Z1187,Z4466,Z1187,Z1187⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5122,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R Z2783 u102 102),Z6172,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z4707,Z1376,Z1376⟩,⟨Z2244,(R Z5492 u106 106),Z2244,Z2244⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z3983 u72 72),Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z4893 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5656 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3092,Z6876,Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z4154 u102 102),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1729,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1729,Z1729⟩,⟨(R u49 Z2577 49),(R Z5810 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3306,Z7133,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7265,(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4231,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,(R (R Z5011 u12 12) u76 76),Z1829,Z1829⟩,⟨(R (R Z2653 u20 20) u60 60),Z5958,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z258,Z3566,(R Z7747 u64 64),Z258⟩,⟨(R u93 Z1292 93),Z4546,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z5242,Z2048,Z2048⟩,⟨(R u103 Z2821 103),Z6264,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3799,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z5540,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2997 u106 106),Z6620,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4047 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z5713,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z7014,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R Z7382 u64 64),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),Z4350,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u99 Z1851 99),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2714 113),(R Z6028 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3617,Z7825,(R (R Z297 u72 72) u102 102)⟩,⟨Z1330,(R Z4607 u102 102),Z1330,Z1330⟩,⟨Z2151,Z5301,Z2151,Z2151⟩,⟨(R (R Z2864 u24 24) u64 64),Z6376,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z3847,Z556,Z556⟩,⟨(R u84 Z1454 84),(R Z4811 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2325 109),Z5580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,(R Z6672 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4079 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1582 93),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z5745,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,Z7062,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R Z7551 u64 64),(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),Z4406,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1928,(R (R Z5052 u12 12) u76 76),Z1928,Z1928⟩,⟨Z2754,Z6118,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),Z3707,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1356,Z4674,Z1356,Z1356⟩,⟨(R u99 Z2223 99),Z5444,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u88 Z2886 88),Z6436,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z688,Z3879,Z688,Z688⟩,⟨(R u93 Z1487 93),(R (R Z4859 u72 72) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z5633 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3080,(R Z6805 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4110 u12 12) u60 60) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4975 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2550 113),(R Z5786 u60 60),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3294,Z7100,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3501,Z7705,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4478 u102 102),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5148 u102 102),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2787,Z6190,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z4715,Z1382,Z1382⟩,⟨(R (R Z2265 u12 12) u60 60),Z5502,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2964,(R Z6532 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z748 u16 16),(R Z3998 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5666,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3096,Z6904,Z3096,Z3096⟩⟩,⟨⟨(R u84 Z1024 84),Z4174,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1754,(R (R Z4992 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2590 49),(R Z5846 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3311,Z7146,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3316,Z7158,(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),Z4186,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z4999 u12 12) u60 60) u76 76),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2612 113),(R Z5863 u60 60),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3524,(R Z7711 u64 64),Z194⟩,⟨(R u88 Z1236 88),Z4506,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5164 u102 102),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2796,Z6216,Z2796,Z2796⟩⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,⟨Z1395,Z4730,Z1395,Z1395⟩,⟨Z2274,Z5521,Z2274,Z2274⟩,⟨Z2973,Z6548,Z2973,Z2973⟩⟩,⟨⟨Z767,(R (R Z4014 u72 72) u102 102),Z767,Z767⟩,⟨(R u29 Z1508 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5675 u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3101,Z6912,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3351,Z7312,(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1082 93),Z4247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z5017 u12 12) u76 76),Z1834,Z1834⟩,⟨Z2671,Z5980,Z2671,Z2671⟩⟩,⟨⟨Z266,Z3585,Z7797,Z266⟩,⟨Z1309,Z4575,Z1309,Z1309⟩,⟨(R u103 Z2064 103),Z5273,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2830 103),Z6288,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z4749 u12 12) u72 72) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),(R Z5554 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,Z6636,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4062 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z5721 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3182 u64 64),Z7037,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3405,Z7514,(R u65 Z66 65)⟩,⟨(R u88 Z1134 88),Z4362,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1856,Z1856⟩,⟨Z2736,Z6060,Z2736,Z2736⟩⟩,⟨⟨Z308,Z3637,Z7846,Z308⟩,⟨Z1342,(R Z4619 u102 102),Z1342,Z1342⟩,⟨Z2159,Z5306,Z2159,Z2159⟩,⟨(R u88 Z2870 88),Z6396,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3856,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R Z4824 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5595 u60 60),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6684,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),(R (R (R Z4963 u12 12) u60 60) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R Z5754 u102 102) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3235 u64 64),Z7084,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3464,Z7584,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1175 88),Z4430,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1940,Z5088,Z1940,Z1940⟩,⟨Z2769,Z6144,Z2769,Z2769⟩⟩,⟨⟨Z366,Z3716,Z366,Z366⟩,⟨Z1362,Z4687,Z1362,Z1362⟩,⟨Z2231,(R Z5464 u102 102),Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z3886,Z696,Z696⟩,⟨(R u93 Z1492 93),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5645,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3085,Z6856,Z3085,Z3085⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4119 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1651 80),(R (R Z4980 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2555 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3299,(R Z7106 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,Z7165,(R u1 Z16 1)⟩,⟨(R u84 Z1035 84),Z4206,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u99 Z1799 99),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2616 113),Z5868,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,(R Z7722 u64 64),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4526 u106 106),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2041,Z5182,Z2041,Z2041⟩,⟨Z2809,(R Z6232 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z478,Z3767,Z478,Z478⟩,⟨Z1402,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1402,Z1402⟩,⟨(R (R Z2290 u76 76) u106 106),Z5527,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2985,(R Z6565 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z813 80),(R Z4027 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z5698,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3105,Z6984,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7354,(R u1 Z38 1)⟩,⟨Z1101,Z4318,Z1101,Z1101⟩,⟨Z1838,(R (R (R (R Z5022 u12 12) u76 76) u102 102) u106 106),Z1838,Z1838⟩,⟨Z2675,Z6000,Z2675,Z2675⟩⟩,⟨⟨Z270,Z3594,Z7805,Z270⟩,⟨Z1317,Z4587,Z1317,Z1317⟩,⟨(R u45 Z2084 45),(R (R Z5282 u60 60) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6350,Z2835,Z2835⟩⟩,⟨⟨(R Z533 u12 12),Z3826,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1440,(R Z4764 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),(R Z6649 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4067 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z5733 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3200,Z7047,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,Z7539,(R u65 Z70 65)⟩,⟨Z1146,Z4375,Z1146,Z1146⟩,⟨Z1862,(R (R Z5045 u12 12) u76 76),Z1862,Z1862⟩,⟨Z2745,Z6096,Z2745,Z2745⟩⟩,⟨⟨(R Z323 u39 39),Z3668,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1348,(R Z4658 u106 106),Z1348,Z1348⟩,⟨Z2199,Z5433,Z2199,Z2199⟩,⟨(R u88 Z2876 88),Z6408,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3868,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),(R Z4849 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z5613,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3046,Z6696,Z3046,Z3046⟩⟩,⟨⟨Z927,(R (R Z4099 u12 12) u76 76),Z927,Z927⟩,⟨Z1606,(R (R Z4967 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z5759 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3259,Z7090,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7608,(R u65 Z128 65)⟩,⟨(R u88 Z1180 88),Z4451,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,Z5101,Z1947,Z1947⟩,⟨Z2778,(R Z6166 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3726,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1370,(R Z4698 u60 60),Z1370,Z1370⟩,⟨Z2238,(R Z5476 u102 102),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6516,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z711 80),(R Z3978 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),(R (R Z4875 u72 72) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5650 u60 60),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3089,Z6865,Z3089,Z3089⟩⟩,⟨⟨Z980,Z4138,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4985 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R Z5806 u102 102),Z2574,Z2574⟩,⟨Z3303,(R Z7127 u64 64),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7207,(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),(R Z4218 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u99 Z1811 99),(R (R Z5008 u12 12) u76 76),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5942,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3540,(R Z7731 u64 64),Z247⟩,⟨(R u93 Z1281 93),Z4535,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,Z5223,Z2045,Z2045⟩,⟨(R u103 Z2816 103),Z6250,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z491,Z3793,Z491,Z491⟩,⟨Z1407,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z5533 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,Z6608,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4042 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2480 80),(R Z5705 u60 60),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7009,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z7373,(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),(R Z4342 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u99 Z1848 99),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2694 49),Z6016,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,(R Z7814 u64 64),(R Z294 u72 72)⟩,⟨Z1327,(R Z4602 u102 102),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5298,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6364,Z2846,Z2846⟩⟩,⟨⟨Z550,Z3832,Z550,Z550⟩,⟨(R u84 Z1448 84),(R (R Z4804 u72 72) u102 102),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2320 109),Z5577,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,Z6660,Z3029,Z3029⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4075 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3206,Z7057,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7543,(R u1 Z89 1)⟩,⟨Z1164,(R Z4394 u106 106),Z1164,Z1164⟩,⟨(R Z1894 u39 39),(R (R Z5049 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,Z6108,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),Z3675,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,(R Z4667 u106 106),Z1353,Z1353⟩,⟨Z2212,Z5439,Z2212,Z2212⟩,⟨(R u88 Z2882 88),Z6424,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3876,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z4856 u60 60) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z5620 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3050,(R Z6712 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z953,(R (R Z4105 u12 12) u76 76),Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4972 u12 12) u76 76) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z5783 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3291,Z7096,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z148,Z3496,(R Z7626 u64 64),Z148⟩,⟨Z1190,Z4467,Z1190,Z1190⟩,⟨(R u103 Z2007 103),(R Z5124 u60 60),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2784 u102 102),Z6180,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3733,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1378,(R Z4710 u60 60),Z1378,Z1378⟩,⟨Z2247,Z5499,Z2247,Z2247⟩,⟨Z2952,Z6526,Z2952,Z2952⟩⟩,⟨⟨Z724,(R Z3990 u72 72),Z724,Z724⟩,⟨Z1500,(R (R Z4898 u60 60) u72 72),Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z5658,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3093,(R Z6877 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z4155 u102 102),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1730,(R (R Z4989 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R (R Z5811 u60 60) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3307,Z7135,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7266,(R u65 Z26 65)⟩,⟨Z1065,Z4235,Z1065,Z1065⟩,⟨Z1830,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1830,Z1830⟩,⟨(R (R Z2654 u20 20) u60 60),Z5960,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z260,Z3572,(R Z7753 u64 64),Z260⟩,⟨(R u93 Z1293 93),Z4547,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,(R Z5244 u60 60),Z2049,Z2049⟩,⟨Z2822,Z6268,Z2822,Z2822⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3800,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1411,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z5542 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2998 u106 106),Z6624,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z830,(R (R Z4050 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1536 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R Z5714 u60 60),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3176,(R Z7015 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,Z7390,(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),Z4354,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u99 Z1852 99),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2719 113),Z6030,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3618,(R Z7831 u64 64),(R (R Z299 u72 72) u102 102)⟩,⟨Z1335,(R (R Z4610 u60 60) u102 102),Z1335,Z1335⟩,⟨Z2152,Z5302,Z2152,Z2152⟩,⟨(R (R Z2865 u24 24) u64 64),Z6380,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z3848,Z557,Z557⟩,⟨(R u84 Z1457 84),(R Z4812 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2326 109),Z5583,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,Z6676,Z3033,Z3033⟩⟩,⟨⟨Z908,(R (R Z4082 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1583 93),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z5746,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,Z7063,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,Z7559,(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),Z4407,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1931,(R (R Z5053 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2756,Z6120,Z2756,Z2756⟩⟩,⟨⟨(R Z347 u72 72),Z3708,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,Z4675,Z1357,Z1357⟩,⟨(R u99 Z2224 99),Z5449,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2887,Z6440,Z2887,Z2887⟩⟩,⟨⟨(R Z692 u16 16),Z3880,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R Z4864 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R (R Z5635 u60 60) u106 106),Z2382,Z2382⟩,⟨Z3081,Z6811,Z3081,Z3081⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4111 u12 12) u60 60) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R (R Z4976 u12 12) u60 60) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2551 113),(R Z5787 u60 60),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3295,Z7101,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3503,Z7706,(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1229 88),(R Z4487 u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2013 103),Z5151,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2789,Z6192,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z4718,Z1383,Z1383⟩,⟨(R (R Z2266 u12 12) u60 60),Z5508,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z755 80),(R Z4002 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z5668,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3097,Z6906,Z3097,Z3097⟩⟩,⟨⟨(R u84 Z1025 84),Z4175,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z4993 u12 12) u76 76) u102 102),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2602 113),(R Z5852 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3312,Z7148,Z3312,Z3312⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33725 ok33725)
