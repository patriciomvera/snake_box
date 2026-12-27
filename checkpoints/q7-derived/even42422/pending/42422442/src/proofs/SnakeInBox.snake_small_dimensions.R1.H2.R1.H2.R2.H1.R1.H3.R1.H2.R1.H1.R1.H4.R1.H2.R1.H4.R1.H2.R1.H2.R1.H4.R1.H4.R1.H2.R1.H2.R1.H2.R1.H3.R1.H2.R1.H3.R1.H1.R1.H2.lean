import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186097745982) (lf 8707908134668730171440) (lf 57349)) (node (lf 794689) (lf 1008906383028650038) (lf 794689) (lf 794689)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 7305586267904576503816) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624254603) (lf 3506477) (lf 8560226107782356140102) (lf 13624254603)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1130485978969063432) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 9445525676248111906828) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3162479) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 98966515908636) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 936833944711200790) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 48932092846101) (lf 48932092846101)) (node (lf 1405158271937331224) (lf 8264925065921484406828) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106505241) (lf 13288824902) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880275) (lf 6789194542823244169252) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335443) (lf 17249067201) (lf 140749837434936) (lf 1335443)) (node (lf 15369281669) (lf 1080969471201927232) (lf 15369281669) (lf 15369281669)) (node (lf 8657575985) (lf 131953610063926) (lf 8657575985) (lf 8657575985)) (node (lf 8657838169) (lf 8707655911099364409352) (lf 8657838169) (lf 8657838169))) (node (node (lf 774704907278172292) (lf 3391803) (lf 9445804952201567518828) (lf 774704907278172292)) (node (lf 103915728511141) (lf 7379508360984463310872) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285802504266) (lf 1130533257969762312) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577798375) (lf 8707836057283482812428) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 108861583835156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972861642219094152) (lf 878307491057238046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515701) (lf 8265060173910305767468) (lf 1515701) (lf 1515701)) (node (lf 15101272277) (lf 16846340214) (lf 15101272277) (lf 15101272277)) (node (lf 13798732086116386390070) (lf 6789194543922755797030) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 9445840952411284226104) (lf 1543577607)) (node (lf 12416508069) (lf 954875284275494988) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877))) (node (node (lf 1006739465) (lf 3424585) (lf 1006739465) (lf 1006739465)) (node (lf 26941189316623) (lf 116558433779736) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730827) (lf 1130485979371716622) (lf 16040730827) (lf 16040730827)) (node (lf 15638257865) (lf 8781442890692871716878) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985504407) (lf 878297595049787416) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 94568603549726) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1130537658029604902) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153393) (lf 6494001593950499291158) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990895282651873428) (lf 900827139401121836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 1098992668690514000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001705) (lf 9445669805729839185958) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 127557845188696) (lf 13355901063)) (node (lf 15637881009) (lf 1144031961552699459) (lf 15637881009) (lf 15637881009)) (node (lf 44535120453641) (lf 123159530176596) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3277145) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 86871887822876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 1130493676355878932) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023324234301610) (lf 7969885230639977381902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1153018272033013808) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 9076626829067826954262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509813789) (lf 11677491246) (lf 6509813789) (lf 6509813789)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8707493781512778776584) (lf 1810525) (lf 1810525)) (node (lf 1153056760913527000) (lf 129754184122416) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 9003074054247129382960) (lf 1106053)) (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 7896071254737473241142) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 8707538817509052563464) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3440943) (lf 9076770970644182138950) (lf 1155085)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 792718755695558664) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 100066027552796) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 1130533258909286422) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143666995246) (lf 7969786154746709934100) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48932092846089) (lf 1008895937198424092) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 14496235547) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007157) (lf 7969822192339821985828) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409359877) (lf 17248952513) (lf 9445624779629170049080) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 13087801408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 109964048269376) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490649) (lf 7305739390291907379208) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 918828892453707908) (lf 3350935) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812916909) (lf 8855256894083166552088) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285802504204) (lf 1130538755527983112) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040911015) (lf 7674521152677973508110) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 7896161312436369653788) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 1130500274633703462) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 954870333990141982) (lf 237595) (lf 237595)) (node (lf 12953526425) (lf 116559775957036) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 936857584546742342) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 9445525690541763067942) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 3375377) (lf 129755660517446) (lf 4764852231)) (node (lf 11879637129) (lf 13691805772) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 112163608428616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942183) (lf 7969885227341442498568) (lf 942183) (lf 942183))) (node (node (lf 3288457225) (lf 3440973) (lf 3288457225) (lf 3288457225)) (node (lf 61027123585063) (lf 9371954879332323426328) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027382927) (lf 828740400520060942) (lf 14027382927) (lf 14027382927)) (node (lf 15638241481) (lf 7674674275065304383502) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782161559) (lf 864774695835664408) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 6715425577628246376478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 11812429872) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111225898279995991730552880) (lf 6789194535126662774806) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080563215) (lf 1080958479508570156) (lf 2080563215) (lf 2080563215)) (node (lf 1466539) (lf 8855301942174068244526) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413)) (node (lf 16577798329) (lf 101166881374256) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9740205143286557491204) (lf 3195173) (lf 135254426697816) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 15033172035) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333810761) (lf 131955757547606) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 7674512144379207122956) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 16845537300) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 8781587005880947834894) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346069) (lf 734173611149213724) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 936849882931986459) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314385) (lf 127553416003606) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 532511) (lf 900818892459933748) (lf 532511) (lf 532511)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 5534689829625983565832) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760108089528) (lf 140749300564016) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 9445840948013237714992) (lf 1597573)) (node (lf 10773348927599370608674) (lf 900827140743299136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 7969732104954111623176) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3375413) (lf 9002983999846767853648) (lf 42334217805837)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1130504670667014152) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 7896071240443822080028) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1153059503383511062) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 101165002326036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715094462601) (lf 13087506460) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764505) (lf 15570526312) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443662517) (lf 127554355527716) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9002947957855609290808) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 9371864829330008408128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345474257) (lf 9076626821371245559816) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 6494001589552452780046) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 117658213859356) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854716114) (lf 1130512369261789222) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084202601) (lf 9445624759837960749076) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269907) (lf 1080971123556745246) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 140750776959046) (lf 9597689991)) (node (lf 15637733513) (lf 1080980471888609364) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 139651399532616) (lf 14430052551) (lf 14430052551)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349))) (node (node (lf 5436219407) (lf 3375445) (lf 5436219407) (lf 5436219407)) (node (lf 91277957943850287122169870) (lf 6420178592157042720796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 1130512367651176462) (lf 13624729743) (lf 13624729743)) (node (lf 1908937) (lf 114358739402766) (lf 1908937) (lf 1908937))) (node (node (lf 118208171532423) (lf 918817891968114712) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 7084369466302363254814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 1130522265537675312) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107217) (lf 7969786155846221561878) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 855771350710796430) (lf 13087637548) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1130538761970434152) (lf 2056415) (lf 2056415)) (node (lf 17248985273) (lf 8707691961886615994416) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10268778629) (lf 3211559) (lf 135255500439656) (lf 10268778629)) (node (lf 1044936280432214152) (lf 16107724912) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101460473106039095304) (lf 139654083887216) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315726437) (lf 91268860657676) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3195235) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477615) (lf 7084333436405832597532) (lf 4362477615) (lf 4362477615)) (node (lf 7583965261) (lf 1130538756333289492) (lf 7583965261) (lf 7583965261)) (node (lf 132507057627309) (lf 9076770939857856561166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301641) (lf 878300893853155356) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 8855401012569777553438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130522266074546232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464107210014896) (lf 140747555733526) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4362313753) (lf 12080930868) (lf 4362313753) (lf 4362313753)) (node (lf 4362592311) (lf 7896071253637961613364) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 7305577260705321746440) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 7969930285327948841008) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597575) (lf 70927023611969) (lf 127555697705016) (lf 1597575)) (node (lf 11611185285) (lf 963877535526600768) (lf 11611185285) (lf 11611185285)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 7969741112153366380552) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3178809) (lf 9076870059731589120088) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 8855220865286147522584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 1130517864806744072) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 7969930265536739541004) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 3228023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 11007123492) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 8560117993903508357140) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307280490633) (lf 810734798842003486) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526453) (lf 105564659515436) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 16846274670) (lf 14564384969) (lf 14564384969)) (node (lf 1103514964915290292) (lf 8781623046772594769956) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076770962947600744504) (lf 11074117765)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10671480967) (lf 3293511) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 9371810764144247308312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 16845471756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621353597059760200) (lf 96766553096206) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87421443301523) (lf 878287699444989976) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573477) (lf 131951865233436) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 1044926383417786406) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186217) (lf 9445705824631253565460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914386137229) (lf 1144001175226966046) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 1153030364848504859) (lf 778267) (lf 778267)) (node (lf 17249001717) (lf 7969885243834116915238) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 130855843250256) (lf 10134610055)) (node (lf 12416491657) (lf 1080981571400237142) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 9445705818034183798792) (lf 1925351) (lf 1925351))) (node (node (lf 401417) (lf 3359063) (lf 401417) (lf 401417)) (node (lf 131403384971407) (lf 7822131141761518780444) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159878) (lf 1071941932995690510) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900690) (lf 1008895936929988632) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 9371765731446508404766) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 1062946277337956400) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 7305739397988488773654) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140077751713934) (lf 878307492130979886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 123156980039726) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 6493884492663606050824) (lf 1728667) (lf 1728667)) (node (lf 17248887001) (lf 108863462883376) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1138699) (lf 3326247) (lf 140753327095916) (lf 1138699)) (node (lf 11745468587) (lf 17047249022) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1130481580922486792) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 7674638245168773726220) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3228009) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446957) (lf 6715425576528734748700) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 1130504671606538262) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 82473304375316) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410069) (lf 878307490923020316) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1107986671322202139) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445818463007429755056) (lf 8707800033984021921814) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6510092317) (lf 900819991971561526) (lf 6510092317) (lf 6510092317)) (node (lf 4228309039) (lf 9371810779537410097204) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 9445399573259522048008) (lf 14832738461) (lf 14832738461)) (node (lf 70927023792239) (lf 8560262124484747264048) (lf 70927023792239) (lf 70927023792239)))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 8781695110963702595632) (lf 155653)) (node (lf 303139) (lf 1080963977066709046) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 131953475846196) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 7674521149379438624776) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3522861) (lf 9076734941847163109446) (lf 11476787339)) (node (lf 15771984011) (lf 85772107743256) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013001) (lf 738675560167014408) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 101164465455116) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 3244399) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 7084369465202851627036) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 1130517865746268182) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 91269397528596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410057) (lf 954870333855924252) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937314840) (lf 8855220876281263800364) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332425) (lf 16845946950) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880243) (lf 96768029491236) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 141304358904001) (lf 7674737348549831868472) (lf 1597587)) (node (lf 99517413499013) (lf 1080971125838446656) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 139650191573046) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 8781442887394336833544) (lf 8657838161) (lf 8657838161))) (node (node (lf 918820095354028164) (lf 3473723) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390243469) (lf 7822230218754297856024) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458444) (lf 1130534357481406472) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257863) (lf 6493929531958414721038) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16308953267) (lf 8855355975473992138780) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130534359360454692) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 114359142055956) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850667668) (lf 900806791725080606) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622745) (lf 112161729380396) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 17181139072) (lf 123709622493337) (lf 123709622493337)) (node (lf 13798700558169410289718) (lf 96768163708966) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 114362497499206) (lf 2617319431)) (node (lf 11208532105) (lf 963882476215304259) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 135249057988616) (lf 876645) (lf 876645))) (node (node (lf 122893) (lf 3457353) (lf 122893) (lf 122893)) (node (lf 61026184060967) (lf 117657945423896) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 1130493675953225742) (lf 14027415695) (lf 14027415695)) (node (lf 1908967) (lf 9076590795872761413646) (lf 1908967) (lf 1908967))) (node (node (lf 118208171548823) (lf 810731500307120152) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702859460757) (lf 7084333437505344225310) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1130538757541249062) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129454063665) (lf 91269531746326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282651873420) (lf 918841537910636588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1107999867945271376) (lf 1827037) (lf 1827037)) (node (lf 17249001689) (lf 8707836071577133973542) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 129756868477016) (lf 13356032135)) (node (lf 15637815433) (lf 1080987066810892384) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745223) (lf 131955623329876) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 8707502790911056789516) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 9371657643955939688476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 1130494775867523092) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 9076689875064563744782) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 13087473688) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 8855301933377975222302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 12349300792) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419347153) (lf 108861718052886) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 253977) (lf 819754099167117364) (lf 253977) (lf 253977)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 78074452492296) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913526968) (lf 130853695766576) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106334) (lf 9445795912016963928112) (lf 1138821)) (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 9076473698983914684424) (lf 17114603743) (lf 17114603743))) (node (node (lf 3020136461) (lf 3457327) (lf 8560262142076933308496) (lf 3020136461)) (node (lf 59926672416805) (lf 8855148807692109463576) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 1130500272620437512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 114358605185036) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 7379562406379015110684) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 1130534358420930582) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 8707655917696434176020) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122774184073) (lf 1008913529384468508) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438467608) (lf 14496784472) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13724904574675183108148) (lf 108862657576996) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 7969930289725995352120) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1144019866924638272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 9371846814931498893376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345490641) (lf 7674674271766769500168) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 100065759117336) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1153006725885853704) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 7969669057857863204878) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 8855392004271011168284) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1130504672680280102) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 130851816718356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253979) (lf 963877533244899358) (lf 253979) (lf 253979)) (node (lf 1515673) (lf 117659287601196) (lf 1515673) (lf 1515673)) (node (lf 123709622395033) (lf 1130517868967493702) (lf 123709622395033) (lf 123709622395033)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 130855172161606) (lf 2617434119)) (node (lf 15637815463) (lf 1144026463994478659) (lf 15637815463) (lf 15637815463)) (node (lf 12027736542807803314182) (lf 116561655005256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942187) (lf 8560181037701221892104) (lf 942187) (lf 942187))) (node (node (lf 5435940873) (lf 3457357) (lf 5435940873) (lf 5435940873)) (node (lf 61026049777679) (lf 131951596797976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845521) (lf 1130504671069667342) (lf 16040845521) (lf 16040845521)) (node (lf 1908965) (lf 7969822180245194080270) (lf 1908965) (lf 1908965))) (node (node (lf 100615985488019) (lf 878307490654584856) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 16845766704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225898279994892218925104) (lf 96767089967126) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6375596055) (lf 1080971124496269356) (lf 6375596055) (lf 6375596055)) (node (lf 1466523) (lf 105564793733166) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130537661385048152) (lf 1810587) (lf 1810587)) (node (lf 16577667257) (lf 7305739412282139934768) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10268778631) (lf 3260709) (lf 140751984918616) (lf 10268778631)) (node (lf 1044931881714614408) (lf 15033983072) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933703852041) (lf 139652339056726) (lf 48933703852041) (lf 48933703852041)) (node (lf 1597603) (lf 8707529812508821061644) (lf 1597603) (lf 1597603))) (node (node (lf 14161436819) (lf 3375457) (lf 14161436819) (lf 14161436819)) (node (lf 35737416622125) (lf 8855211860285916020764) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448841) (lf 1130512368053829652) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 9076734911060837531662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910025) (lf 711654507528044572) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 8265060166213724373022) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 936849887965347896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506789224625) (lf 129752439291926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 794655) (lf 954870335466537012) (lf 794655) (lf 794655)) (node (lf 12685058205) (lf 7379562419573154644020) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 6493920521460625080328) (lf 6241820701) (lf 6241820701)) (node (lf 1153055660596461752) (lf 7969885249331675054128) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 108863999754296) (lf 1138823)) (node (lf 10773348923200854310916) (lf 918839882200670272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325167) (lf 8855337975369133785142) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 8707601867903835865096) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3359031) (lf 9076770976141740277840) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 8855211858086892765208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 10402988040) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 130851279847436) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626117) (lf 3195253) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174817457) (lf 8265006121918684200988) (lf 16174817457) (lf 16174817457)) (node (lf 14430150867) (lf 1130494776941264932) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 7305739396888977145876) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307280507017) (lf 1144000075715338268) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 7527136367765052981292) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 16846225512) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547861) (lf 140748495257636) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 9076734934150581715000) (lf 10000343173)) (node (lf 12282355879) (lf 963880284506996808) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231119024) (lf 8265096213702441074752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345441489) (lf 9445561702846107680776) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671480971) (lf 3162439) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298815690) (lf 1130500272888872972) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181778) (lf 3506559) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 64324987297813) (lf 8855446047466539712540) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217428) (lf 936839992360697894) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913489) (lf 7969930269934786052116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 10940039198) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130534361642156102) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 118758396592166) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 118761215164496) (lf 10134560903)) (node (lf 12416589989) (lf 14227767363) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497927) (lf 116561923440716) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885))) (node (node (lf 106505) (lf 3391829) (lf 106505) (lf 106505)) (node (lf 97318524477583) (lf 6715326497336932417564) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681615) (lf 1130517865209397262) (lf 16040681615) (lf 16040681615)) (node (lf 1925227) (lf 118756785979406) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 918841536568459288) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1044931880975925296) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107185) (lf 9076590800270807924758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 999886538786652302) (lf 878301994572759086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056347) (lf 116559910174766) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971)) (node (lf 16443580633) (lf 9002839867066505691184) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 110511187370117) (lf 3227943) (lf 140753058660456) (lf 110511187370117)) (node (lf 1400875) (lf 1144046259834699888) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 138004682096667) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 8264925057125391384604) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1130493676490096662) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 8707908115977032499214) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945346057) (lf 819744752848519196) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1044936275599491099) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8892402629997261095088) (lf 7674737329858134196246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6509797401) (lf 12080144436) (lf 6509797401) (lf 6509797401)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 8707800048277673082928) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204363) (lf 70926084087873) (lf 129754720993336) (lf 1204363)) (node (lf 15369347237) (lf 1008911880586788928) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 8855401025763917086774) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 96766150443016) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3211577) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 97318390292645) (lf 95667712540696) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 972862740790706184) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 8707800028486463782924) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 7527172387765978988572) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 16845668388) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8707691946493453205524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007061) (lf 819741998096760862) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 7527172396562072010796) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 16375832692) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023543) (lf 9002983975657512042532) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 9445705844422462865464) (lf 11074183301)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 127552476479496) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222791) (lf 3342663) (lf 11745222791) (lf 11745222791)) (node (lf 8707709974640019669132) (lf 8265042148516679974936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 1130512367516958732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1621357445551800392) (lf 7969786151448175050766) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 100615582834835) (lf 734173610880778264) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 139648446742556) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854716052) (lf 1130533259983028262) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722695761) (lf 9445831925420820168724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 1144021518340046878) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 7379517380278345973806) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1153059506604736582) (lf 680011) (lf 680011)) (node (lf 16577896681) (lf 8781541983078813581350) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 134154378182736) (lf 11208351879)) (node (lf 15637880997) (lf 14362632278) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887))) (node (node (lf 663561) (lf 3408215) (lf 663561) (lf 663561)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 999913480043151502) (lf 1130534357884059662) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726059) (lf 134149948997646) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026202252887867526) (lf 1080947480969371672) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 7527136360068471586846) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1130533260654116912) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363537) (lf 7674674279463350894614) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080612377) (lf 1008901984982138926) (lf 2080612377) (lf 2080612377)) (node (lf 4362575917) (lf 131953073193006) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 6789032397843495747592) (lf 2056395) (lf 2056395)) (node (lf 17248886969) (lf 114361021104176) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1006739467) (lf 3375405) (lf 140753461313646) (lf 1006739467)) (node (lf 11611234443) (lf 5829873772398985314328) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 698139315229851656) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 7969786150348663422988) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 3260777) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703085) (lf 7084360458003596869660) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 10403102742) (lf 14027432137) (lf 14027432137)) (node (lf 1080994218401956012) (lf 7305586274501646270484) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5972893717) (lf 900805692213452828) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 131951999451166) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 1107986673805738040) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913395) (lf 9076734915458884042774) (lf 7986913395) (lf 7986913395))) (node (node (lf 532505) (lf 900819985864613942) (lf 532505) (lf 532505)) (node (lf 4228309023) (lf 109963242962996) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 8707836077074692112432) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 155655) (lf 141304358953199) (lf 9445777897618454413360) (lf 155655)) (node (lf 319523) (lf 1080971125167358006) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 7969669054559328321544) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624270987) (lf 3359023) (lf 8560262136579375169606) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 6346391613663047041048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766045382) (lf 1130493675550572552) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443547813) (lf 7674674273965792755724) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 7822239228152575868956) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1130522263792844822) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324271) (lf 6789194534027151147028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972893705) (lf 963856087936163868) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 95669054717996) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 13959913552) (lf 53332287332377) (lf 53332287332377)) (node (lf 16309182643) (lf 8707655926492527198244) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 141304358772929) (lf 7969885253729721565240) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 12886237248) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 7896107289032050409536) (lf 141300197744825) (lf 141300197744825)) (node (lf 106390194929471084095537232) (lf 9445525674049088651272) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918828891447050372) (lf 3506491) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577765) (lf 98966247473176) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 1098963530357309448) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577847527) (lf 6789077437138304417806) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 16308920467) (lf 112160655638556) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262711230546) (lf 1130537657895387172) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114718383) (lf 118757188632596) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878684850667656) (lf 918821190502998046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 9371864818334892130348) (lf 12953526425) (lf 12953526425)) (node (lf 119311307448473) (lf 17181925504) (lf 119311307448473) (lf 119311307448473)) (node (lf 17114783987) (lf 7674638259462424887334) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 118760544075846) (lf 4764803079)) (node (lf 15637733541) (lf 1080976073842098252) (lf 15637733541) (lf 15637733541)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 140746616209416) (lf 942181) (lf 942181))) (node (node (lf 3288457229) (lf 3375437) (lf 3288457229) (lf 3288457229)) (node (lf 61026184060943) (lf 8855446045267516456984) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966988999) (lf 747682759824424974) (lf 14966988999) (lf 14966988999)) (node (lf 16175145189) (lf 9445525677347623534606) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834823) (lf 819738699561877528) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 828759092217905179) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926083956785) (lf 7305658333195195957270) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 8117414155484147122316) (lf 963877534184423468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130538760359821392) (lf 1810643) (lf 1810643)) (node (lf 17249001657) (lf 9445705834526858215462) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1122313) (lf 3490079) (lf 130856380121176) (lf 1122313)) (node (lf 15637880969) (lf 1080987068958376032) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964745) (lf 139652204838996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 6493920523659648335884) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 6641602571436743295004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1130500273425743892) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 8560226076996030562318) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13745439023113) (lf 1143997876692082712) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 105563719991326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 16845832248) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419347121) (lf 114359276273686) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 4362330137) (lf 864790095440904244) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 8855256909476329340980) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 7969633025762309292040) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913395896) (lf 134152230699056) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 1204357) (lf 9445881521099733975230) (lf 9445804919216218685488) (lf 1204357)) (node (lf 1466531) (lf 900825489529700416) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8855301946572114755638) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 9445408580458776805384) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167620109) (lf 3506479) (lf 8707836094666878156880) (lf 5167620109)) (node (lf 59926672416781) (lf 86871619387416) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 828737101985177608) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 118756651761676) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 3441009) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 7527136358968959959068) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898653896) (lf 1130537656955863062) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 9002803822876323872788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462613) (lf 10940022812) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 14496522328) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724904574675183108148) (lf 114360215797796) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 141303419248833) (lf 8560226100085774745656) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 1144021520621748288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 7822338327135587500096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890961617) (lf 7969822176946659196936) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3154370575) (lf 3473729) (lf 3154370575) (lf 3154370575)) (node (lf 103915460010125) (lf 7379562404179991855128) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 1130484879725854732) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577781927) (lf 9076473702282449567758) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836371475) (lf 3408255) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638464533) (lf 116558702215196) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 11141341222) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084202605) (lf 135249863294996) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 8855446056262632734764) (lf 516157) (lf 516157)) (node (lf 15101272217) (lf 1130522267014070342) (lf 15101272217) (lf 15101272217)) (node (lf 17114783959) (lf 7969822193439333613606) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4764917767) (lf 3522833) (lf 134153707094086) (lf 4764917767)) (node (lf 12416508041) (lf 963886881576763476) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9445624753240890982408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 401423) (lf 3490125) (lf 401423) (lf 401423)) (node (lf 91276186993368266130636814) (lf 139648178307096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14966988943) (lf 10403037198) (lf 14966988943) (lf 14966988943)) (node (lf 16175145161) (lf 9445561706144642564110) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171532435) (lf 900803493190197272) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 1130512369932877872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107241) (lf 7305703369191469744150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572064459407374) (lf 11544059948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 9371810776238875213870) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1130538760896692312) (lf 1827027) (lf 1827027)) (node (lf 17248985321) (lf 7674674293757002055728) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 110511187370119) (lf 3326245) (lf 129757942218856) (lf 110511187370119)) (node (lf 1044936279761125512) (lf 16107462768) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 6493929530858903093260) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 94568469331996) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192781) (lf 1130522263658627092) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 9445669792535699652622) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825410071) (lf 878288799225069596) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130517868027969592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419117745) (lf 130851950936086) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6510092319) (lf 1008905283517022260) (lf 6510092319) (lf 6510092319)) (node (lf 12684992669) (lf 7527136372163099492404) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 6789068426640514777096) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8707755012281399296048) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 70927023743073) (lf 114361557975096) (lf 1204359)) (node (lf 10773348927598900822020) (lf 918841539252813888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 109963377180726) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 91268592222216) (lf 2089183) (lf 2089183))) (node (node (lf 112710479093899) (lf 3408183) (lf 9445795929609149972560) (lf 112710479093899)) (node (lf 90673421184014633310388236) (lf 94568200896536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 16845438984) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 135249326424076) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670533) (lf 3277173) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880044) (lf 8855301932278463594524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309199059) (lf 1130500274499485732) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 7674674278363839266836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428007063) (lf 878296495940796446) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515703) (lf 8265006130714777223212) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 15838961772) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 9076689887159191650340) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 9445669815625443835960) (lf 11074084997)) (node (lf 11745419399) (lf 1008916278633300040) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620096901296) (lf 8855392024062220468288) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9445746397716005191888) (lf 108860778528776) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11745222795) (lf 3211591) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486564) (lf 8855301930079440338968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280989769868) (lf 828739301008433164) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1621357445551800420) (lf 7674593210272011567118) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 84023517546404981246148614) (lf 3539327) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1130517866820010022) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 9002947938064399990804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 10603749406) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 8855247898978539700270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007709) (lf 1130537660177088582) (lf 1007709) (lf 1007709)) (node (lf 16577650871) (lf 127554489745446) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 127557308317776) (lf 11208302727)) (node (lf 11879620745) (lf 14228676692) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 117661435084876) (lf 15503909063) (lf 15503909063)) (node (lf 1876163) (lf 8560262102494514708488) (lf 1876163) (lf 1876163))) (node (node (lf 401421) (lf 3424597) (lf 401421) (lf 401421)) (node (lf 131403519221927) (lf 7084261378811794538524) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 1044920335231418382) (lf 14966907023) (lf 14966907023)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 954870333587488792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 8855256897381701435422) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 1130531061630828592) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 9445525681745670045718) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581552459926) (lf 864786796906020910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1130538762373087342) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 9076626843361478115376) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13490135177) (lf 3260711) (lf 130857722298476) (lf 13490135177)) (node (lf 3154485291) (lf 17046986878) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098123534344) (lf 138005219033115) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047258149) (lf 96766418878476) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 8855220867485170778140) (lf 7583703087) (lf 7583703087)) (node (lf 6510223433) (lf 1130494776001740822) (lf 6510223433) (lf 6510223433)) (node (lf 1080994218402152652) (lf 8781713106670514438158) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 48932092846103) (lf 864780749122306076) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 8855446048566051340318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130534360702631992) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 9445624760937472376854) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 532509) (lf 13087703092) (lf 532509) (lf 532509)) (node (lf 4362592287) (lf 8855301945472603127860) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 7969660047360073564168) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 9076734929752535203888) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335435) (lf 17249067249) (lf 130854232637496) (lf 1335435)) (node (lf 12148056197) (lf 1008913531800387648) (lf 12148056197) (lf 12148056197)) (node (lf 70922862534705) (lf 117659958689846) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838173) (lf 7674638242969750470664) (lf 8657838173) (lf 8657838173))) (node (node (lf 112711552835717) (lf 3277113) (lf 9445795942803289505896) (lf 112711552835717)) (node (lf 97318390292621) (lf 6715425574329711493144) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 9002947933666353479692) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309074) (lf 3277175) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 8265042150715703230492) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1130512369127571492) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 9076626827968315326484) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007049) (lf 864780749256523806) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 8855337969871575646252) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 16846323828) (lf 14564384921) (lf 14564384921)) (node (lf 69826975260727) (lf 9076770951952484466724) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 738671712145571973) (lf 3482023) (lf 9003074058645175894072) (lf 738671712145571973)) (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 129751499767816) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745353871) (lf 3375433) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 109961363914776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815628) (lf 1130533258238197772) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1621357445551784008) (lf 8560081961807954444302) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 118207768879251) (lf 878288798956634136) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 7527046288075924013086) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 1071947981182058534) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 7969732112650693017622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 846763051944411276) (lf 878297596391964716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 679963) (lf 1130531063778312272) (lf 679963) (lf 679963)) (node (lf 16577896665) (lf 7969930279830390702118) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 135253889826896) (lf 13355835527)) (node (lf 15637717129) (lf 14362001475) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852103) (lf 139651667968076) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 8781713103371979554824) (lf 1892547) (lf 1892547))) (node (node (lf 663601) (lf 3424599) (lf 663601) (lf 663601)) (node (lf 7010555477762724118670) (lf 8264852999531353325596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 1130538755930636302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943819) (lf 135249460641806) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900678) (lf 1080971123154092056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 7822284265248361283614) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 1130537658700693552) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363505) (lf 7969822184643240591382) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 253981) (lf 1080971124630487086) (lf 253981) (lf 253981)) (node (lf 4094074925) (lf 139649654702126) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (node (lf 17248755897) (lf 118759067680816) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 9597722763) (lf 3391789) (lf 140753863966836) (lf 9597722763)) (node (lf 15772000427) (lf 7084252369413516525592) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 1130484879457419272) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 8707655913298387664908) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583834161) (lf 7527082315773431414812) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 16845553686) (lf 15101206733) (lf 15101206733)) (node (lf 1067481769849749676) (lf 7674521155976508391444) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331252) (lf 139648580960286) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 1130538758749208632) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 9445669796933746163734) (lf 16577896691) (lf 16577896691))) (node (node (lf 794649) (lf 900827140072210486) (lf 794649) (lf 794649)) (node (lf 8523341879) (lf 112162266251316) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 6789077433839769534472) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186634747966) (lf 9076770958549554233392) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887647) (lf 8781713125362212110384) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7379562420672666271798) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 8559964864919107715080) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 9002983994349209714758) (lf 7453250302387237781643)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 1130494775062216712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1099008067021611172) (lf 8707691942095406694412) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 86321931657349) (lf 3342703) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 8264961085922410414108) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579145) (lf 1130531059885998102) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 96766955749396) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5973155865) (lf 963877533110681628) (lf 5973155865) (lf 5973155865)) (node (lf 12416639157) (lf 7084360466799689891884) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 16846028880) (lf 48933972287513) (lf 48933972287513)) (node (lf 9224480056519836713138) (lf 9445525689442251440164) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 9076689898154307928120) (lf 1089541)) (node (lf 125905692565637) (lf 12885450816) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 8265042170506912530496) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 101164197019656) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828892453707914) (lf 3522875) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511117) (lf 8264961083723387158552) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 1130537656016338952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 7305586271203111387150) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672429731860) (lf 1130538757407031332) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372026984762366017710) (lf 127553281785876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878684850651272) (lf 918841536971112478) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581241) (lf 8855392013067104190508) (lf 1581241) (lf 1581241)) (node (lf 14564368537) (lf 936857579513495579) (lf 14564368537) (lf 14564368537)) (node (lf 16577880279) (lf 9076590809066900946982) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 127556637229126) (lf 2617368583)) (node (lf 12416589991) (lf 13690830915) (lf 12416589991) (lf 12416589991)) (node (lf 47833655336967) (lf 8855355999663247949896) (lf 47833655336967) (lf 47833655336967)) (node (lf 827427) (lf 7674737322161552801800) (lf 827427) (lf 827427))) (node (node (lf 122889) (lf 3391821) (lf 122889) (lf 122889)) (node (lf 61026049810471) (lf 123155503644696) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730823) (lf 1130494775464869902) (lf 16040730823) (lf 16040730823)) (node (lf 16175145189) (lf 101164599672846) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879239) (lf 864780748853870616) (lf 118207768879239) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1130504673351368752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111225898279995991998988336) (lf 7674593214670058078230) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130531064315183192) (lf 1810635) (lf 1810635)) (node (lf 16577798361) (lf 8707908129171172032550) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4899151881) (lf 3178789) (lf 134154915053656) (lf 4899151881)) (node (lf 828759099600830600) (lf 15033720928) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3440987) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 7084324429206577840156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1130504671472320532) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 8707800029585975410702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759301653) (lf 1144021517937393688) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 9371810767442782191646) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130512370469748792) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 118757322850326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6509813785) (lf 878307492533633076) (lf 6509813785) (lf 6509813785)) (node (lf 12953559197) (lf 100067638165556) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 8707502788712033533960) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 135251742343216) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 1335429) (lf 9445881521099197104318) (lf 9445831940813982957616) (lf 1335429)) (node (lf 10773132750418740527108) (lf 900825483422752832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325175) (lf 105565330604086) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031))) (node (node (lf 5167751181) (lf 3244337) (lf 8781623070961850581072) (lf 5167751181)) (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044953874766045320) (lf 828747552714588168) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108257235077) (lf 3457393) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686381) (lf 7822284264148849655836) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1130538756467507222) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 9445525680646158417940) (lf 16175194343) (lf 16175194343))) (node (node (lf 119307280507029) (lf 10469531676) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 100067101294636) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384981) (lf 16846094424) (lf 14564384981) (lf 14564384981)) (node (lf 16443662549) (lf 118758262374436) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 1157564758318907584) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 918844288233209928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 112163071557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 8707691939896383438856) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9961448981879698046982) (lf 3522881) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884133) (lf 7822284261949826400280) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 1130493675819008012) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864357) (lf 9371900838335818137628) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 16845684774) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 140747421515796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 123156845821996) (lf 499755) (lf 499755)) (node (lf 14564270233) (lf 1044943975603830854) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 108862791794726) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 135253218738246) (lf 4765048839)) (node (lf 15637880999) (lf 1008922877850550356) (lf 15637880999) (lf 15637880999)) (node (lf 12027736550504384708614) (lf 131954818023496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 7969930263337716285448) (lf 1892581) (lf 1892581))) (node (node (lf 663567) (lf 3539277) (lf 663567) (lf 663567)) (node (lf 91277957943850287122169894) (lf 6346391615862070296604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 16845488142) (lf 16040730767) (lf 16040730767)) (node (lf 1974505) (lf 108861181181966) (lf 1974505) (lf 1974505))) (node (node (lf 100615985488007) (lf 900827138058944536) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 1130517867491098672) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363565) (lf 7674638250666331865110) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 105014031999119) (lf 11543273516) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130534363923857512) (lf 1827019) (lf 1827019)) (node (lf 17248985305) (lf 7969822198936891752496) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 13490004103) (lf 3162407) (lf 134155988795496) (lf 13490004103)) (node (lf 1044936280432230536) (lf 16107044931) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745161) (lf 139653010145376) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 8707538819708075819020) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 9371720694350722990108) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510223437) (lf 1130537656821645332) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823917) (lf 8560262105793049591822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972893719) (lf 878296495806578716) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 972878680487821339) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445818464107210014928) (lf 135249997512726) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 237593) (lf 1080971125033140276) (lf 237593) (lf 237593)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 9076689893756261417008) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 70927023743041) (lf 118759604551736) (lf 1335431)) (node (lf 12148121765) (lf 954870336271843392) (lf 12148121765) (lf 12148121765)) (node (lf 9371810785588483047582) (lf 8265060179407863906358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826975) (lf 7305658325498614562824) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3424567) (lf 9445840965605423759440) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 7084333434206809341976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 1130512367248523272) (lf 1925323) (lf 1925323)) (node (lf 7449927719) (lf 140746884644876) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136348821) (lf 3162487) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1130504672546062372) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 7969822183543728963604) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094446217) (lf 878297595452440606) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 8855301941074556616748) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 16846258284) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443416757) (lf 8707836070477622345764) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 8781623057767711047736) (lf 10000375941)) (node (lf 15503581351) (lf 1080973874818842696) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 114358336749576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911367) (lf 3260743) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 105563317338136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 10403020812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13282160193960349040712) (lf 6789194530728616263694) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517546408279848181766) (lf 702645109250031640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 9371954881531346681884) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070630109332) (lf 1130522264866586662) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084202545) (lf 8560262109091584475156) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85837127663780156267462668) (lf 13087522846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1130538759688732742) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 140748629475366) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 129756331606096) (lf 13355786375)) (node (lf 15637815461) (lf 1008923977362178134) (lf 15637815461) (lf 15637815461)) (node (lf 14430036103) (lf 8855446073854818779212) (lf 14430036103) (lf 14430036103)) (node (lf 1876131) (lf 9076770936559321677832) (lf 1876131) (lf 1876131))) (node (node (lf 663565) (lf 3473749) (lf 663565) (lf 663565)) (node (lf 131403519221903) (lf 7526983236581629083676) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 1130533258372415502) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 963853888912908312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1062946276330831899) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 101165136543766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459918) (lf 864786790463569966) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130538762775740532) (lf 2056403) (lf 2056403)) (node (lf 16443449529) (lf 9445561724836340236336) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 900803497552822404) (lf 3309863) (lf 135255768875116) (lf 900803497552822404)) (node (lf 7181033515) (lf 17046683715) (lf 7181033515) (lf 7181033515)) (node (lf 12101532535098593320968) (lf 1130480481410842632) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315693605) (lf 7305703363693911605260) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 95667980976156) (lf 4362477613) (lf 4362477613)) (node (lf 7583965257) (lf 1130500273559961622) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218402152620) (lf 6789077440436839301140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1677893641) (lf 864776894858919964) (lf 1677893641) (lf 1677893641)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1130537659237564472) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464106941382832) (lf 7969930271034297679894) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 794653) (lf 878307492667850806) (lf 794653) (lf 794653)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 8707529810309797806088) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 9445669811227397324848) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597579) (lf 17249067233) (lf 135252279214136) (lf 1597579)) (node (lf 15369412773) (lf 1080969474624847936) (lf 15369412773) (lf 15369412773)) (node (lf 8657575993) (lf 123157516910646) (lf 8657575993) (lf 8657575993)) (node (lf 6510288977) (lf 7969786148149640167432) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552966797) (lf 3359035) (lf 9445804950002544263272) (lf 112711552966797)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 8560262104693537964044) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230218758660702340) (lf 3342711) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 1130522264732368932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718439) (lf 9445561709443177447444) (lf 17114718439) (lf 17114718439))) (node (node (lf 828746454143238280) (lf 864777994370547742) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 109962706092076) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 16510050422) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975031351) (lf 9445705833427346587684) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1105927) (lf 3547567) (lf 9445804923614265196600) (lf 1105927)) (node (lf 11879637157) (lf 1144024269602144328) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691536) (lf 130851011411976) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 783713206178758790) (lf 3408201) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 112160387203096) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 1130538755796418572) (lf 14027415751) (lf 14027415751)) (node (lf 16175145191) (lf 8707655914397899292686) (lf 16175145191) (lf 16175145191))) (node (node (lf 87421443301511) (lf 878296495538143256) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 8855211861385427648542) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1130534359494672422) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084186161) (lf 9076536757075279380502) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 990878240020267148) (lf 864785697394393132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056381) (lf 8855256906177794457646) (lf 2056381) (lf 2056381)) (node (lf 614427) (lf 1130534362313244752) (lf 614427) (lf 614427)) (node (lf 16577896633) (lf 8707800042780114944038) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 140751448047696) (lf 11208417415)) (node (lf 12416589961) (lf 14362894422) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 117661971955796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457404407816) (lf 3490135) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 8781505959783715651750) (lf 8855148809891132719132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 698140415546802196) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943787) (lf 140747018862606) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 10939990040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 7896071241543333707806) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1130538758212337712) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507191877809) (lf 8560117995003019984918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4362330141) (lf 11678277678) (lf 4362330141) (lf 4362330141)) (node (lf 4094074909) (lf 7084369478396991160372) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 7674476113383164837896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 15638143161) (lf 127555160834096) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11476770955) (lf 3457325) (lf 7969930297422576746566) (lf 11476770955)) (node (lf 11745452171) (lf 7379400274593406222360) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 698140414741495816) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 8781442889593360089100) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3342697) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678124) (lf 8264952078723155656732) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16174948557) (lf 1130512368188047382) (lf 16174948557) (lf 16174948557)) (node (lf 1080994217999302828) (lf 7969669061156398088212) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 48929945329673) (lf 918820090991370268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405154423445291032) (lf 7084333445201925619756) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348761) (lf 1153022670079524920) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662547) (lf 8781713111068560949270) (lf 16443662547) (lf 16443662547))) (node (node (lf 6510092313) (lf 963877534855512118) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 82472499068936) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634616894) (lf 9445705840024416354352) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))))
set_option maxRecDepth 524288 in
private def p31837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c8ea48ff915223fc35a51e98d32151422651e7a376011447e8069108b23a442243758d56015c22c437386e60f041ba51e5806246728a6c2032299475610291d4a3c7056c0068076a3c308141ac823122d61aea423c91b108d477e333865b23bb156c22c51db801a00240aa51d98012055a8ebc205045e210403451d58d22012c118485390ea0d464828852869b0d441dc834ca3a7183c2288568a3a317bc8e7c6070c6d47360a186130ad9472e28291c98c1218ea87fc41321fd471e5fb815d87b20f6c5c6415982ba00540ac51c58926136a8e1c0e102311bfe2d491a68a17142c2d488270c791bee00d80952191194637f86510df521fe488887ea38306fc07090c8a37f138426c8085017d220e4588882a37b2b1c0f78b34a3771a3c35c51b984ea0b428dbc36b06ce09a28dac6d70e4d46ce8d88a8303ee2b1a8d8c1ef03fa2cd28d7c07d0141075e1de83b70c1a075a4cec0b3004908f62068411047924ee4ce894703d224ea4cec1e303f626728d6c32f229546ae205836ca353193c3288726a34f20ac31e51a583c607f45bb508fa11e422c395908ca1770b443f790baa1a3061c0bd8f1490fb434443e4831906223d2109c203005a0a4410951a381c2047a8d0c07d017d467e30785dea33b01f405250d1924e24b2562c1af21a2177a545d19d158a07ac545519d83c607f45ba519b84124666356823ca32b170c8ca51978c1218dc8cac5c709b1464e1d38432a32346440fd8ac6a3234624559518f840244fe0fe8ab6950307f44a3495983f6256249ad13f150118fe18684308c7b18fc2e1863c914f24d41da88b1114d46361b1892f112f248444b4a81a31a2a040ee8a88a31b078c0f78adc950f46348c7820103d62a1a8c7d18d151207a4559518d83c607f40fd8b60a317209c40f8727220310448804aa38a462a8a8c4c1fd03f630fa0e1c1ad0385461e1d3842a886b10d48c2c20103fa07dc53e51838c1a18da53dd18303f607a40fa8a7aa307460c53e81dd150d460e0f181ef15a9460603e80a2a2ff06cc0d680a292272494489517d841609ec012517b840a45e61ac8230a2ef10142154831906222cc2255175802e19b28b9c69d089710dc2254915886e013c226478d8f1a21ac4828914a2e30c6c1ea4841a17e21028b7c0e90aa6147a8b6c60909b521a60289142908721a44928842911f246c447516ba17e23d274ec0d51d3933be6bb832d19dd45a602884da91ab248446a51678e4a02fc26d51658cda1fcc3c085dea2c72ccc0ee8b74a2c30fcc2114e67805a399a8afc4370891457649188b2a2b7080c109515983ea07bc55a515780a601da8aac0d301b6036473c4cdf82ee05ac0c18ef698ff014402b84da98f7337c63f816318f5337e0bb816b19bd453e3f9914ea2a7124c25a51518c1218da8a7c77f0bbd45361968675005e08528a5c20500960d5c117914986fe451e43789231131450e13c8083017d430e070811a8153186420a880e814f029c00580a88b67103486141d5835e0752254c60b2285129625285b3095145162f185830c49450e3f888250812203a8a0c1f7150544fe0fe81f703d629ea89ecc3f18da205c6374435886a2a040fa8ab2886b07bc0fd8b128247125c3fa86150e32203c1e186e0823b04740068122886710d41db8432906b146c264856a9067001c41a8832a277020425580a4a27342cc47550e18606438289bc413102144d639a868b0d7544ce33a8212a2630dc42b6831b0a260482897c68b0e621aea896c32307a944ae21e84790d461162894c31b06dd449e436889aa24b248c47a5123850e0c5288dc1ad22354486070815a90231fc4408489d920a227288fc5f50bbd240647a89231201131625f84c50ac2177a66cccdb19b2177a88ec8f710db24944344839907221b2043c1b3010d238648288e0a237177c1df81c4a23317c424984fd0969445e10c802485c7132426382e2a22b1fc411e86a90d5a2042889c209047944460738154a21f03840aa50a98be642a2886c3ed0381442e08a810500494426080810f0049441e13c82e2838317dc0e051058bea14ca881c3a507ca0c3421551018c2e06bc05e81d6a1e306b487850ff8fe21854392880ea1fb0824357823ca1f70f9421750f9903e208461f50f78b5e4292877c1ad21dd213e482884ea1eb17cc59250f38be212d246cc92b11b1237e493887c91bb23bc46f483b90762372878c5f921df0f9c0e150ed860e10b2875c6d1091d42ae2fc90aaa1d31b5c37b50e7860e437a872c90f0e8d438e13c82de92531d24487c9291256242241ec83d121d43861f2842aa1bf0e9421550af873642ba173c3c905cd437604d81c2a1b7082c10683d4a1b309e415c50d78292068286ac2fd05ee2e72863c3f1218d215e4938856a1a7085c1f482b2a1a303a40ea50cf887e11042ef50cd8a22152a865c3eb0212429a53fc1fb03ea29fa864c1c3037e0fac08f50c786320d8a862c3930349430e0d7814103a9430643390bf924621ba457c935084620fe41f88aea17742ec40050bd80d605140d250bb9262222e488888a910b24ac44250b981c2009285bc1af03ad217e495885ea16b24cc432c8ef10c942ce4958928a1630ee41b750af87c610aa856c3e9056942ae0d6809f21530fb40e141c1835a042c0e050a7835a0702852c075034d428e37083cf0bbd) (ReplayFast.packedGroup 6 0x4afe8a98493257b170c26c4f3f85b61aa48894f3d9e7a150479f452f881a0dc2295c52f0a5548fe026923ea5770e3c21552b9880610b295bc31b068d4ad62e985dd09b54ace33d9238a563196437a52af8dbe01fc14252ad881210c2955c40708614aa6298811ea54f101c8f452a58bf24a6245bd1f90a7e22da915d125245548560259214a54717bc29952a1a2ba45ca94fc619216d4a762f884b2a53719cc35c529987ce429a94bc40703a13cfe2a28f9c9e7b3cf429f8f3e916f22dc470858aa52b10340e8529386ae47ea7cac31d01d91af62e786368d7715042a18f948c831af432086baa52318340e9528f80ae475a946c61903b1125624a8086a517185c0e9528986ae0d6479f4007800e21da943c00d250b014c90752838932137a940c19300ed48ee023923aa4ff1a44117527d8d4e116293dc19100ed49e6858842c8efb1fac3be87e89177012445d487990f245ca93bc6730d7949d6070920ea4e71b2c3e387d30f0e19b2938c5cd0baa136a937c82b086549b630690b6a4d7207c31e52698be606fa29ac5cd0a6922ee8b9869d058221e645d8879045d495e8a8860924c547868f08f8e889701243a1868f08be112c8ae88f50d75492e4148432a47b188c89e52298c124712910c617082a42da907c15702b610348f4c617216d479e3e68432a3c71abc22c51e188ba3e2a8ebc6a308b13abe7c680cf1d5d22a68a8860911514706867924a82631a44098513380b2478a88ac69123c1437602191d6a193119c8f350c7835a4702851c1ad219124ae338920e924f1a4491e49218d22495a48ec043123524461049114920b1fd485148f386b24882270c04309c1191e025864691df10dc8f448ed809e48a2474c2032265239e2fc90dc8423080c108420f8406083a10ac203042906de0d481b691630de486341cd83560732115c2050455113621b844c845f0814117422d840a08b23fec7ef0ff9200e3f788028fff1fbc3ff47fb8fde1fea227c437089d20063f7880090bb22c442e484d91622132472c8ef11d9233647788cc800f23a400348b991d222e2465c9111195230e48888c29097244442548c192422302451c927114520de4938836918f249c46348a592562292449c92b1125238e482891c8c9b23cc32645c191ce1702452c8e30b81228e47285c0876b22941da48a191460ed241bc8a10769001e41b8006a46f198437b521b835a486a8c1c5f3230547462c691d0a3bf01848ef51ff809e47fa1bac43d06e908f6104823c842719dc109516f888245ba8b9c04f22e5399e0178e66a1c3101487050a9835a42a287ac5f121e903b60d880ec8f0f1fcc3c3428584160a12405c7f1101520363f8880c901f1fc440741bd835a06f20dfc1ad037d07160d681c48453081c11446e18fea1b8222cc43d08b10c9e10683268a3f110428f41d3835e074a0ecc1af03b107460d781d0a26f185489b51f38d5648da054c7f1015143f603190fc88931a3c21b91f30891499e2898568a4cb04e40125255872a0562118c691040a4954118433b86760f5215ec4990bbd0ade15b83bb0579498e2e384de8c87190c35a52618e6a1ad292fc7b50ad9497600d80a0a4b711fc21e855906e944962e188a98b8e136a437c68f10de44948dd485b90b60ed447788a490f322a443c52598742047a459c5c50ad121be102843710de22cc118844d06a614f40ad44b9892612e28b5d16b0d6d15c6347857090631a3c4185257a2f249568b586b8a4a7185c928c49309b11bee2fc86fa91a7249c469524f841209b291fc437247d493624b86f4a497453c2ef80e90a3d492607285dea48f0814165822ea48b08141185215840a1a4490a519980be08241b59198a4871a3c2255241816a009291fc541089948f63a086baa3e308148f8523b8d2247f2040c0810bbd48e636b86f4a26f1c9489b520f8e7a1ada2b2c565241d11f6030847c8a5714ac2ef44d589aa177a91bc43d00c2159c22c5235a28e0e02919c91d120a21d48bc522180864882270c17d0662246a26ec4dd0b9e138248dc359229245e2481c91b1205481634e804f040a0b0c919492390de248c44c9204a4671b5411792318e12241e43c88a9120d48be305863a913f24ac44f83b4a45b1b2c33651fd840a47f2915c6090c6948a61ab91fea44f0664912c03300ed488e3688076a3f7013c8fd91fea4431a6c8bc877b123f1e8c48f88788a771ed41b945378a6e171429d51fba3f621e290fc7c1086548763da856ea43717dc0df52198baa173c2b4521787760b72428c92310a1191e3238641242b0d5c11852138baa15a28eec49309bd45e610291788e0f1fe4383447d8d4610f423e91dca423197432f8024a41f157c2ef520d8d2a1c22905c037014548260a481a4924b1e94336491f9152247a478c92511e2193248bc923122d04d60018134a40f081402191798d3645e2890c18d2241481620d8380a40706e40905201840a1a6c1af8230a3ff081434e8230a3fb0b0411751fb915222ec8b951f9886e1a6429f844c91ff105430c81d490a71dec3d142a791fe21e214ec2a7053a0f522b8c57110f104c6102816d06ae04c44298230a3ef198439351f58ce21ae22abc5570aa7154c2ef51f38d72457447a51f1858608ba2b8c8a91176112a2b7c56f0b9a15c28f7c59123db144c2b651eb808204d40018068a3ab)) (q (ReplayFast.packedGroup 6 0x136aa29c2bf10f31a7443c5415879e0f14a0a5451840e00e4012544f81b23522a26c23505b9512e15584b1014d51260a481a285a70b4c2715447a88e077c0f6898aa88f25e40f08a1ca88706b40d79442a88b26844b681f9135d510ea2189a103ea25b2a21c1dd03d225e2a20c1ad035e2b52a1fc4b122fd50f60d681af287726240ee89aca87312d43284c7f8bba174c63f54378cb21bdaa1ac357224d50ce13182b4a8630f3c1de81ad0366028c0538039056950be0d881b30412018c012487f90fe22b2a16c76109b150ae3d68568a85306b40d78a7aa84f36046c884631b15509620e8a10a847117c6c05421887a1362a0fc397282f0524a0b541d879e0f140d981af017e506e26b82dea83319ec36b874d0ded505e3da8370a82b0b7c9fe54139a9203646494d7f883610846bf5411877a0f14215540f8bba174c271540d9b0211946c5434580760d124fbc359083a27daa05c5dd0ba61362a04c207041209a2a03c1b1035e156c0ab54058d1a1ae2a01c045280306240345211836206cc90853ff8cb21bf269ec00f00220f2c2ec86d724e522e643b88b9089d32de65b8d4897371cac35a4ae995d202345cd4cb781aa32da66cd231045d331666282c5058234f2662c5dd0ba6172c2ec8cc5058633629fec1b3035e02fa9fdc8e9138721b447b86b492df270c046896e95ab080456a46e78dce1bb433653f9888210f42b553f78d0214c29fac6130f6a054c2b646dd8fea1b742ef53f38416082416e53f18bee021403e85df077e070a9f7c14d02a200921a2c34527b54fb621f84b2a7d71034309815303a930ee2fe85ff18754fa6309814303a54f9e309814303a90a662ea85cf0ad90a5614c83af05294f962c893d4a3bb13fc8ee4ad583ee07ac56a45518aa2177a9f1c6070b2a18da9f0c7af081e4f7e30a880ca7af0f6c17593d6a7bb19843cc53db8d0a08a2172c7ad0c222032170c2e507860b829ecc60f027a16742b6521b8216486a9d6c3eb275944de3d69136a7af09d414b53cf84660dca38ac715279d4f560858532a7a7051c0d253d18c16207c9e7c413101d4f362f990caa797102441293b6a6f720b49bd53c9874a4f129e3c51b01d94f16189924aa1cf101487353c38b5a18e29e0c82b26594efe20283e727770ea49dd53bd87524e529ddc82b085d4ee61749340a16b1814200879f2169066e2f983e7214e1024412860b033610ba9dbc3e3073610ba9dad1f323c60dba9d9c4010c0a20029d8c60b0c714ebe24c8086a75b04240de51f78cb647da9d5c0e527531e0428f53a785de4d329d2c3e3085d42d60978803216a0732917c825245d4e8e20293a1873a10ba9cfc7af10194e763f78c50a73720a499a4ecd9c66031c76653998be6472a9cbc5ef23954c5e2f79316894f129c2db8624a72b0f9c2175393862610ca9c8c30708614e3e202830b08614e3613a82ef052d4e2e305881f0c714e062f99380a713124c25953878c0e18ea9c2c23923551ba637786e90cd94e0e1fb87fea703209c8e5537f8b5a4df6413937b8a0a18f295dc40325754d061d4926e96d34d045b4537991ba152a99dd0e50e8e16dc99d890aa6ef085c18e8346a6eb085c1a353738e0620029b8c31b06954d060f4934118514dbe2f990a9214e00dc04980fd0049066e0cd8638a6db17cc853536b8c124da62828636a6cf145c07653458be64d129b2c3a526c701ac0d2535f875210ba9a0d34126bd4d86084834aa6bf07ac626535d842e0d22994c3e506064ca29adc5130ad54d6622a866ca6af0c449aac82926a70ea42195341a682077458f53518c0e165c31c534f8b2e45429a6c70321c94d2e0358270a693147c98653118ca64c429a0d341268f17cc41593458b5a4d0e3048638a67317cc99c534183c62af299fc82908614cf62048821086143968728800a677231c2535339905a472a99bc60d0b654cae3f7879f06324caa99ac403072210ba999c3c905694cc61e182b4a65f045c853532d8c0e165431c532b914e200a994c40508614c9e2f99298a64b1e7c3ff532390564c6a990c319113d4c5e3039316a63f0f742f48091263b03dc0db531b8b424c662f78638a62f163431c48dd91ba24ca98ac2b3262709f437a53118cc21bd2987c23305b94a3e2f990ee9e8b17cc0e14e1788060e3c2174e019e8a3804027804d1bf538067a28e17009638027a2c041008601147a2448189024a3a893d2e7065e449a986c037024206b40dd85dea173016485c530b8d3a08ba984c0e3064d4c1e36f83d49e7f016c79f53058c260752981c691008649fc922831926030fe4450c2d11116228297fc60b10194bf6476835722914bee34886b8a5f3227c43d8296a5ef0cb410752f58c2642da901c03724054bce46d8546a5e319d496f46df8dbe0a12977c7290c814bb62ef855581ca147a2a7c5550a9e177a975c5f909654ba626685de89ab134426a51f18d2e47c2973c32f0cf20852972c31b06e1449e893837ea5c703840ea52e18326455a940c05125014b7e016828922b54b76025835724894b6e46a85c0a5b310741be52d788360e0a96ac5c30ad9467e289919ea5a7173431b52d1865a45348938382a59f00d415b52cd87ca10ac965c3c305714b263078568a58f185c0ea52c582120fac961c5f9214d4b0608483eb095e429a25ec89506c512de25b85c70979) (ReplayFast.packedGroup 6 0x43f479f84d8a90716740a181a2a903183c8f1547f8d4a1edaa3ec5af28cd51ee366848ca8f31b9462c547782722672a3ac795043e0d32a39ca6b14ce02a46b0871912490a061409440a8e31144243546f843a0d32a36c3c305750ece38983b2a8d704341a3546980a201640d054678da21faa07dc45109b903e607d800301f150fe106943ea8cb050c908435d8fea09f41ea42cf86ba0b3a932c13f24c9518e112879506995186367876ea8bf04e49b3499d81722672920c12312490ece30a880e86c30ecc163836086cb02ec92042cd859a0ecc1b2544f816e513a111c223021a0d327e0cfc11efa0d5c81a545d842e09b2a2cc26900aa09c25decbbd015a2d4aa2bd1a100124672a2ac6190b65514e081811300494a7e36b82b49223244402d929e8e2316643884bd785e20bf45eb545187920eec1a4544f81620092a26c1d5158a056a532c31f0f0d298e5318a650cd9510624b86e0a87f0c74012543d8d9a1dbaa17c103004950b685381c3006e0292a11c1c3214e00dc8ce5421903a3522883c413220d507618f83d4a83310f4242541587aa436c13e866ca82710fca10540f8036056aa05c8f710da0842a03c7810cd9501630a880a850b020c14248118c32105440847218e4219b2885c5f722154f562d293d491df0fac47754038baa12ca088c1110a6d500633687b304760dba3d9c7a90f6619b2385c70b0e1e19b2297c31b0a5d4fc61f590a6a7cb183c26f471188a215ba386c70d0e2219b29d3c3ff274d35ae40b8d6aa7b306b49f85373808650029b7c465280504c602581308df7002c37d536187fe4dca6bfc5fd1afd4cce339940493ab19e44ea532f8a364f62992c51327c94c3e1f59360a5ef00bc97b51fd808e47f28b5c60522d543361fe90cc9d5718247554da98c1236a2699c6151a654c2e01c9458a51b013c985527f80c2501a477c5f7265d013602688ee8e13101c93646958e5e1a5416286d50e11239e0d688e6a47b0f9c0e052118c2e370a652c6831949478e03191e2a35b101c9f351ab8c1a168c31c510ba14e070c03e910aa2d710043ff5169846646aa866c60126494326305840f10193aae24984fd09bd370e20880bd03b137061f6936e8283103418d814107121ebc1b84daf82a64a526d4c5f109fa18d21aed0b310021ff42dc835d113d361626f85c70c6935fe2bb90cc9af7102c9874d6b87ee1c0c17990e49ac3186420a880c9aa70504206836c9a931c4c0544d3da16e2da269cc3e926664d72699c71f0f56202a680c53f1d5533ee02d919a999b333426f4cd58e3219b225cc4ff097133368d0805d09b124963d58924998b10549464ca580720ac41144c8f847a0752644c02b0cea4322641c04324fd31fe2fa8493233d280e02980e10316056a4fcc1b1036651424eac333042922ee8b5822e8de313ec8e245dd86ae08c22e9c05902bd01bea278c93195636540d881b300de32dca1f85d30412009421e82510de1174e0378cb70ba6116c0d785dd2342507464145dd9b2a32ac65b943f198a3522037c06f0ba732dc65588bb0ba6484402b805500a21774a13869f281d17766478d488ba736546559459287e174c2ee80770de210f4a1783ab04d11bc66ca94591176509c6a48c891b2117766558d95287e31fa2e9ccab22fe36540d981ad01421bac378943f0bba174ca26940a8ba722ec6ca8cab287e1bc4a2c917f036606b405086eb0bba099412881b1077a174c1e285cb079617640d7807702c2275401289f90f9a1f0429883490ad20dbc090815f034527e61de83c5085a510a4eac8bb077a174c1e285cb13f218d421689d493f336543789459117606c42e983c5079617640d787cd0f8215a41b7815f256a468415f8d0113f233ec6528d2c93f327e427b8a02994b0d5c1af8d7a8bbb32ac12885dd079e06c42e983c5036610f402b8459004a507416e84df0e4e1eb4406881f10422756a20943c917722eca098cab00ae11fc90884590b3a01da0cec077033a09a245dd44f1926275445d81af194a2da4a118d84994b32aca2e8d9493ab27546c848bb93aa17742e9845b2826120c6558ca51aa636bc45d8d3909b617742e9945509b122ee66681b3035e013c45d8cd528a602fa666c05500a234e445d8cd4995700c465b4ca5994a36540d681b328ae32da652ccb708b617742e98d4922d23222647cd811a5a22ec6664c898bba174c0d78d811b0a346434787430cea1adc47a8cc52542468469682db09b1320e15f8d811a5a21e6027887893ab1b44a2783bd078a0f2c4ea82450fa6094412787d9069232246528c831956323c216832f083a2fda4ead42d1b2a19ec1de85d3078a172c4ea86d70d3e34f4a2694190fa632dc15887c70fb21f7c37a880d085a099c258872700ee4b8415f863b02c2340406e923d1ac134066998f8d1b8635ac6808da91b821a648d649d5996e36544ea8009287e502a662cd8501a233324ead44f0fb23524a0a83cf078a0b7c65b81b1077a06cc6498cc5006210c41328d7f13aa2764012542d9b2a1d342ee85d328591bc60d681b301421bc4051545da87e32daa2dc67b0de951660d681b328af0ac40505455836606bc16d805b017d45d600c9174a89b005c00c867b079e0f1436b874d0d3e19b4a2b872728aa133ca2654578ba60f141e585d90f4a20343e68786a8ab17742e987270176))) (q (q (ReplayFast.packedGroup 6 0x433ca0385dea9cf45d400f80bea92f135c2678484a8fb0eaca96826f0fd651f403892e09e1b0cbc1968f0ca8f354ec18a531d81ce1e0a8ded3e10c7d16d62da8889966a07d461f4887873e087403882668f071e0c19345b5a37a18fc20493b7180218fc20491bd18da2cd45d794e705f607745bb8d6101521864910879b0e0216cc0ea80ab183e04941688bd92a764d4a168c31907be06a413a83f905a2228444388890b6a215c46f8897036e0a4c1968362a27b01c4110826c8c7f18fc637503f81760b82766c3df0bd64c72432c3a5292d18fe31f8865187e07ec1d58ac690cb18fc61f81e916ee440431f8c3f03d22ddc0fa8b3518da0bf4432913d17b21c0ca3c8c3f03d22ddc30b85b303ea2cd48558c5909e20fb45338a6b1d9a5534a978c009d9b40fc81a850d099e01d4766547997b21c0c61f913d062a545c806861721d216cc8058c1f28f20de49628c00aa5f0424a5d821729120d1a56ec5f9020e5622457c8af03ea07a456e48af962607745b0488d915e4332432d1910c7f2194446863f0752564a31fc3e5080e18fa446d49710cb56441d4952f2b2231b421982e9175e2ddc0ee84010c0a2cd41f38e17085e307c2028bd90e0609d405682d1216a22344458c6710ca24c40e68803024a1e6cab14b45968a0774579552fab220ea4aca9591080e4edc8d68c6d085e0f5c1f38baf18022cd460f8c67035254bc995c27526555656a749591ab22564e56381e316ed4e961cc93a4ab2355d48de558f828e01440d2535f880e4d7aac6c407258d04de1fe8136ab170f9499a433587b20cd2a3cd479175d562604d81bea2d30c848b445b9a2022dda1b0d0b30fde16e41b055878f4e14642b455858f4e1ec43745583aa3a52aaa6ec99d29ba0092ac0c51b01da0f342ef51658d56459241bc27507ba20da955c3e7255555fe1899192aafb120c9135169872a45a2abdc00b0036047aabcc099038943a687486d72a8555de8a78798aaeb0f9c2039573874e10baab8cc59175e1b94636556f872a0dbaaa3cbd72a8e2f1aab6c19303a955ae10d8268aad30eac367826eaacf0acc36b86830de9559600e8017017d54fe3d6953eaac716743f482630349558647187a0aabf0f9431f532187f24c82aaec7850a360c9aaadc32306dd556638b8770a4c7170c9315557860208cc20590e2aaab11ec03b451d8a3a1e1a7bec35b1ef94fce20880bd27e5488e9118266aaa7006c00680a2aaa3006c051550d860209e405e8d7aa30f10141f28301230d04de300950c82671c0c85a4005826e0014099554f8ef2133c3b8554d86f2307aaa5c4cf03a155263da87e8aa8f2f5c17a8c3ca1f7101c87d409d8432027415b55458062028aaa1c64f0e4d437e20390deaa830c3420383e5230d4636095918caa7f163c8f6553d8f3e22c2003c437000d54b6134952d04dd54ee05482d724414e462029390aa730e3421655378d4619b2901c03724ba480a003c04f000e4a32a9ac3131026464aa99c6d104dd54c6410880c8dbf0b5c18a42d985b21b7aa97d10117b14cae1fc87030c024caaa96c03527b554ae17d8a62a31b0ff43cf918d219954a633f82b6a3df052430791eeaa4f1a843db5525861610142164303880a0c0c21647938f2619b2a91c4410a611c8601c8037068d1c6e38d8720a9335474a4c80a4aa431b64271551f8012046aa8ec01300120292a8dc01f00220282a35c21d28d5546688790a6aa2f44f44178fd6aa2b017c170551384fe4ebaa88c497233d543e34186f6aa1b1e7c401550b8e3a1c8c3365509829e052c012541d8fe65072a83c03700720d3236fc0830dbd541628d85dea90f185c8679486aa07023c37285e9267550be47783eb035a17e496288e70df650bc9f8535989be137424b9358a6f318043cf90cd0af614440959378a73f103c9cf5501881a0dbaa44c617291153fe1f58113069a00e40de54fd80c2056aa7dc8c711a6128c2dd8524a9f309a41388055222553de019811aa9eb1b2c13642cf87fe2214167546f821a51baa79c05902a90d861fc90b311260d8444f43b388120ecaa78c821276d53be2d786cd0fd553b61ff870305a153ae20390b6a9d3185c2d950af880e42baa3dc50328f5539e5d7808b1669208ea728bd88767208c1d954e5815a2ddaa2cc0930556516401254e38a3615aaa70c27906020ad299dc4f105ea0ffc381933aa9bf46840049180a9bb04fc9455385828a4e12a6dd3310859536626790b6a9af101c21754d58d521c9aa69c5cf29a3024c04354cf933a4a2aa66c5190f4e1e4453254cb8dd2510433654c98f3e04ac70554c781521f1440854c58b3a15baa61c4d70add530618d836ca97f185ca5ec1d500b242daa5dc3e9022602640de54b9a1664332a5bc99d03a152d62e185c709c552ce24984e2a963014c0aa54af88a2183c26c54ad87920acaa55c03100ed52a600580be99ab147c2ef480f8c2a34cc66a880ea8ff47dca3f4337866e0f52a53c27d288151de30b81d528ee42daa52c59d0349528e029815aa94300c4159549f881210baa4ec3d500b2450aa4dc2251a715266006815aa92f0c34219549584e209a48cdc0552335524e019834ca9231ebc6b0548f8c024d82a46c0990565522ea45815a9223186420a8910a9170c7407083468b7316e43ff548987820c74a43c99d216d0d861b087fca90b) (ReplayFast.packedGroup 6 0x186ca395479876e0dc2518ca4d146615dc51854758b5e167422c4a4d8afa160c5265473a88e26840fc896ca87f105c1ea54358c1e15aa758c5cd1d6150760308458a82b004c00480a0a81f1abc33653ff986e15dc61c53e596e615dc5b753dda7ca1162141c2830dc1240648086b4844b1e541128686a73f19b413e94caa67b466471c532587820edc1a44dafa1fa36bc8f15213a426138a956c01b001a029229cc7970a7146e610391b89d030804740524f887a49062e885db09b145de1f19176a37f0a8c25b51bda8a6429a8ccd19920c146e610582b4a333119c8224c2d8bca178c6165191aa0e46728aad19d0379425e14582891d3530c658c808d1861317e84b8ac10afe317a84bc5850aee2b0a6efd0fd04d929062f285e3148137666ef915501ae03746ec508b87d650fc1a58349040e514a81bc207249d323e3569199191d3df61038f7c959f023456750338c9e4ffa816c00b001202fa811c20103ee2c2a7fac615102210548f981d49f830fa4a0a4fad91a614927d2c5e70bc62cb27bec20904cd393e83f908b08ce393a7a7d431196d3bb6047808b15ad3bae01694349dd3043407f899c9d93116432d851e9d870c747614ec58abe1352761c0ff01d92b9e0468ae69d7b17946174eb788b21362142c3eb035a1984142941c9d6b3f3c7d682c3206d314e2f285e318a53ac62ea84e29d47004ca074e8183fa252a712c015001204823c9c603025e07323c7c78f0f2521f69c6887d26c12ef62d39109034d0d9e1b392aa96eb1a0431fd3dd0de916d618c8836810b021417485b50c7e43fcaa383e7255926be1f39538935b10249d248638bee4c92411c3e7293d2026ab294e70cd91eae33680110451039e02894a900ed021631f90ff0c7e021430a880d076e202c9cf8d3301ce16d44048eb5150e0eac5ba8823183e1eac75b8ec306b20d6c7588eeb1d451eae1d58f3f099e1eac3688b6909ee3fd47d283591f991eae1d587e904de066403591a103790216073863f0b6a202475a8a87075626bc0d687f10f5e1eb40428fd71dd23b1406180c7019e2ef44d68e810c2a38947fb806b00ea01c48cd850d1f5217e4249809506ae177c01280e91ea902163d587ad0f4a1ebc75a8a87075626bc5ba8bd91046307c63383f9010a3adc20f8a1b16c204bc3018ea3039a218c4458ebd0da21b2c8f9866d0c2a1c6424b84e29d7b3af4764873123722eba042c7ad0f4a1ebc75a8a8707561fc467d85d30c2a02140d287c704dd0216a8b81ad00d601d48d080bf16d2486c04284f70a3e177c2fc850d1f4a3d3c1ab8fcc9dd7017c8894ee981ce33ec2e98c1f1f520d5c7aa4ee58d861fa2764c7ab0f5e502475e94f90e621ce410d8ec11d7e1b5c4924eb587ce4cf2404c63f21fe202270ec1e916ed20268de919101ce208c40480e716ea2a1c1d583150b6a42ac70e8eb50fd21b445b4850d09ee417a75ac0e716ea2a1c2ce85af183e2da428684f7206a3bb484b85d31ef9387640480e716ea2a1c1d583150b6a42ac31f8a6b183e3874368824b0d861b2c5b4850d09ee3ad4ab28ee50c2a167440584d70e32561c3364eb59dd63ad47644ee598ce039c31f85d30c2a202c26b8ee520663d6c2a290229c3b0c542da880901ce2dd454383ab21561fa43f185af16d2143427b8ed101ce2dd42da90ab150e0fb431f86151016203438c8f3f0786387437a902d1dcb107c61f480981ce208c31f87ad01ce2dd454383ab062a16d48558ee51dd220245b4850d183e13dc7768cfb0ba63f02772c3ab0da2098c3e38b690a1a069427b85d31da1202618a85b514d618fc3d680e716ea2a1c8558ee916d2143427b8ee51da21fc41f681ad1012436c3d283ab28e6203c08494749dcb46fc7724ee9875601d42d790a5034a03f40af806109153b965b4850d09ee3ba43988ee4a37f1eb41d58cfb0c2a49048df826c96eb30f40f48b749c3b086c340826d057601ac8d049db9c3a0f524d6c9ad015a276aa39c7f11012436c3d295171e7e490440787830d960f54434826ca483081c10d82a5248146fe035807506ea14348df45d3aa2e174a75ac3591d694c1ea8b94f2935f26bc0f48a1ca32316d431f83e7081255ca742c01b06424c1a16cc6550de9039e31f87f10b6a186405480e714d64884a3c8f3f082a07540d6919105b24eb41f5888700fa436c93242d9a32216d4073863f28f218640548a6b24423cfc20a81d51ac206b470e82d907da51f436594730c7d0b66910841501521fc486d83d51d0a0b628c8c5b501ce4aac8c85479a92218fa98ec219291926262fb853281cf262431f84150c3216d40d687f1263a51e491081d507da039c86d8a6b133a53d604c810703794c7631f84150c3216d43f8931d297a0754073829d882a5244172815a81cf0fb40d680e701c20a740de531d931251e431f4e1d86d24c724c4c63f0b6a0f9ca6b839d06cf35841f394d7082a18640ea8367297a488405481ad0fe24c741ea82d9053a06f417291208b6b54ec4c4954d115e10d431f8e850b69377e8aa8ddf01aa3872742c41528ee0864a7a4ddb9d0a035c06d8dda9d0b3a140698e2aa05b40bc39c902ca9eb35843d283ab0c3216cc05492211e7e1054a3b94f5101d26264c481f5143553d603894f4aa9b262c0fa8a1caa7716d431f84092abd54be0c881d4aa2f006c00a80bea80f)) (q (ReplayFast.packedGroup 6 0xd7c67c49fd887a2ae436885d10bae10f42b983cd078e0db43f889fd146628fc3cf8d7d1a862b561ab8d0e9573363c64a84651b052ac63fa87f30ba21fc435087b70cda1f1c9fc48af915e363a501cd7108c6359a491c633085620ba457c4691b0d08b61168dd304b209541218cfd1a5e35946a5921506ae05b4491444d95aa22ba116c22d08b600d4970844c8ab7131c6c3444d845a116c2ad91f3087a374c12c8255048609743fa87f3040e1f9c342866d0d4e11341e883c705be0f341b78da11a5e35946a58d9906b21cd41618bbe889b0f441e382df079a0dbc1df933f1b4234bc6b28d4b1b320d64161844c8ab708b42ad8dd292571ec42b448e19b0e117c6c1455b8ab6162e6c184631b1d156e22d803525c1113620d8bb8845b09746c9913522ba42fc12c82551a9611345018691247608b467e804b25ba47c46658d751ae248fc26b8d66845b48ec348855b19f233042c58d0f06b247fc1168cff0586135c685458ba4b645cc67f455b8d224b748ea8d7d24b645cc6b3444d889a1a44501444d8486095412c91351a9624ac47d88e1217e1fcc3f8855b140648ec92283531562113435585670f6d11368ae90bf23e249141a98ab924761fcc3f8844d0f6e1a948b98db2889b14f42ae844d1b5a33446d98187099e162c30f8daa95731fcc3f88d750d4a1edc29e8567089a359a558d135217e47c412c8ab1199635d426b92a11acd2ac689a90bf23e245748bc8cdd1baa135c553d1731b6d156e12e824304aa44d46a590bf0fe61fc42ad8aa70d56496c2b391f30f6e11ec1a98d2f247608b41618ccf292e03746df4aa79406013c6c14a03848634ba2adc24304aa096489a8d4b125623ec44e915d0ab62a9c1e683c706de0efc2e887f10bae10ac20d8cc71a62350c5dd8a03180e01d455c879f156216642b44c0796d230ac556879f02863092501c17919c6280c29e915e9777301c1c0818702f234dc5dd8ce2998f013c6db8359180e0e040c381791b5a33ac5ddc59914052a9e6b3804f1a55156e121825904aa352c2ad8aa709922eec06e8d34977713245dd80dd1ad92eee1ac80dd1b892a9e2ad824304aa096489a8d4b217e2a9c91d8cdd06b2332a553c5d1078e331c0688d3508f634f22adc24304aa44d46a590bf0ab634bc91d8cce8ab70f341e3824304b20dbc12a9135217e0f442ad822d1a56506c5538bba8ab70afc1e683c7048609641b7847f087a097401a87f50fe6081c8998d2b0ab62a9e23f8d370ba2172403a847b1a6a18dc30f8187154d44ce12a8d4b0586135c6cc455b8fce1a14336843d08aa44cca3b85d288ff11fc2ad8193226544d612a8d4b0486096447a892b1ba709746c9492ba3f610f43fa87f3040e24ac33686a7226924ae341868512561a4469d8d410e7a49da495c92b2536374a8fdd13523f60afc69788791b0547ee6b287f50fe247ec35292ef0e4d47ee6978da106b247ec6c15135a26a3662339c6731b39452674484631d19447e08d93b7024141f61f381bc91771a4445d4fb787ca0c442184f9383aa2da2551c41529e1244e20495308f17183420381d4826b124c88f40c98f8204d406482511f6d03263e087c72b4e569409a80c88c93569482840c99f6e3914828824b09923fa40648ede826b1f043e387bb0f92567422d906b20fa04d413182572b4a55347228f9320a200ac8f99149224d04d609a905f08b63fa43c58edf058219240648e448c93061c83e825d1f260cbc324905123e63dc4263914b0d2e41ea324d28d0c9221d23c5d07d08b6132482895a504ba01447c9832f0f16244c03b8aa31cb245261ab8f7095473fa483e84330316106c29b834d1e5e148c5f74913a0fa00cc0388537069a2a8c797478b82c2060403b80331e5d04d622d84e52b4e568c12e8251090247cc29e8fb720d641f47c9878b1ee222641ab804b02ea214409a91268c93227496b464786ae0dfc44c8649217e191a324c89b1132244c85f86489e730f2c1e2836c9cb345248ff4df99e7239640c08df89e7306240be8f38ab47568c8284f3b865a0cbc79d55a79c8a41ac235905eab4b41ac2328e44ab4741ac22e905eab4300b4893559f80a201da48ac69d122956763e487c120411e2e810907d1f263dc47db817506ae0cbc1bf46498f16192496e559b865e419a818cf8d206256661998f14ab2f38b40b78dfcab2b206463855939c820cbc713559183ee2b7aac4c42f266a10243db55658c0e4d6a623c4f509de311aab1c3e3264a10b2aafd4d716d1547e00a951ea9b70f94a6d554d9c8a0624810554787c64c942174f3d8bde14c42e6863890a73e7479e8852aa7717cc0e254ef875220a4a775539801600240398bbca34f16b48d3518d86324632a89c50122a1541e18683e5257553ce20886192442075409c944e85f30be421153dd86f2108a453c7ef04ea229c9b041cd880207329ead3dd09b94dbe2fb93d48f2700ac9b746fb835a1bea1fdc3fb0f2551be1cf946ea9cf0f9ca6b545f8202517a8d5c5ef2355275601789d48a3b02d4a894325864a1472140c71d05010f3e1e7806f0dc60ef415c54cb80563e32437c04f10dd49ce3619272a76b01849da54a987fa2ee2a4fd49f12da07cc49e549f83c2079c49c549b8cfa526a4cbc3ff132d52362ad941c97870fdc1f983f1178551f632a86630df948760a4921ca8e7) (q (ReplayFast.packedGroup 6 0x330432482611c4e107c5118cf11c7e1cb46818e3c99e3133c6f180c31bba13f4008801f268617cc051496f984a326c23284631c76338c21e8ab91562324c6608011003e0e9c2198257061a383c6788e3d09fa4d0c05285f31bba0a444b74ce3984a14145584c9b984a2ac42828c9b19c5340e27e82d98cc60b62678c6630caa13f437c4ce3887a38d264dcc25156210f455c940d08de330482890471936107c210901304c23f6264dc43d20a2326c8248ce31446031c3968ecf099e412a671c43d00220e9c219830d018e034c7678e8909fa467264dc43d0022007c06980d91d123f6425882ab0149309621e8ab9193638e4008801f184a17c42f980a301a63a3266ece39087a414c2309044993710f4a068c9a99a717c49f64ccb8c12504a663c6090bbd330621f84410c5618c42ef4c2b809e0b0c91891f095632ac421e8e3508ba38da612c609219d304e21e84412855301e17e87488beb17d4a914bbf887a2eee368807509152ee66c78d8b219d2e6e3f8860b219d2ac621e846b08ca410a554c031091d27fe7fe85451ea127f632786590df11ade33a86b693ef3c940be9016924f0644a51492187ce4e3a476c60d0c7121e643c80d9019a379243ccebb018e387a43bc3e7221521462d38536906317bc31b47aba88e51123a1c6d72a861bd239dc637105d1ab63669418808b0114921467f8fea1fc416a94d48bbb32542308d868ae327f464a442d8ec610c2003c205000d0a9e153923a84b71fcc3f886ab13ed00a64ff8029047e03646a542538fea1fcc21e940e845b15743f987f10d5a0dac3db40299a5e27fc116825b0052119c02185708053096c85f88f5045a00a4129842d0bba19cc97d864188de363a2eec7d11a96363c6d2846f124d10b601487d704b642fc47a822d04a619cc21685dd08da361a2eec6910d6e352c3a18d86885b00a43eb825b217e23d4116869104a619cc6a58d83098e49846cc425b808608b4014825304b611b42338d4b247647c42168d830ae7131c6cc442d9b7e36ac26b8cd284b708b401482531a96096c3e8842d124e369212dc22d04b610b6021802904a608b46a588f523e248ec6cc8ccf09ae4a846c1425b8ce64bea116c02904b6364a014c0291b261b0c103867f0ab6095c6b2822d0fea1fcc33685731b42352c1df83c70f821f1c368842d1b4a2ae4a1245739a5e0f1c1e6879b06b20dbc505455b8fea1fcc21e9536805308b40148c94809b00e4151919c805308b4359826f0052119c347804d0ab61902026c467008a20c2014c22d0d6609bc6b28029040e34bc6c180430d22013490390bf11ea15cc2368d87098e366451f8d970ece23b22b9c691222a156e8fa872911da365a026cd830fe61fc46d0804d0ace1aac8f9866f0f6e116c1a98230809b1fd42ed83d30ba217246d08d83087a4592020c2bf10f100a66b2857304ae364c2b985dd005234bc02088ed0d1a27fc90390bf11ea28fc6cb40418d1a27fc39480410c821ad423686451a5e0d64903887511c61e843fc8d870eda3692020c8f5217e481c69740298bba1a342b989ff0f36095c1e683c706da01342ad830f0e7633d469f804102e21d7c3ae87531a6a34ec23686710d6e1f8c47e8345108a338c01480688e77156c026868d0086481c88a90bf08da119c47a86b50cde1cec194891d02e2342c3af8d028e771fd43f982071b061eac3538d988ab70134476855b0ce2342443b8d3a8ab71a3435a88f5217e156c2369207173634fa2adc68d0d6a156c02189208ab723f442288f510a233d41ad8171182647ac55485430b5e34da026c68d0e5223b45588d3b19ea34fc338873b17361ae447a915d009a156a5cdc4670ab7156c6984ab18e5223b4346804322f242fc47a88771a1634248fa873b08ce156c67f48ed8fea23b243bc04322f242fc47a8877108a1a340b8891d06522ac4490806901a647d4337802704520a941518cbc956311b42338d830ab63662476c2a52a1d17762b98257079a0f1c1b6822d11da325469785dd0d5636822eec43d0fea1fcc103866d0cde2ac46c980430bba33f2558cd930fe61fc42378da11b1e27de2ac87b691db15cc12b83cd078e0db411689f711da364c4ff89fd88ce360a476cc9519fa34bc1ab817113fa23b490a8db093fb1fcc3f8887510ee0d4442291eb0a7a1edc6d049f79a5e1a241168e010ae6095c4fb86a51ba232a46878db708ce48540b88877217e211447a80d300d24a6c65f80291bae0a8c1a28cf093ef1a241168e010ae6095c1e683c706da1ac44fb83571902341c67f8467106227f24ffc22d192927de3449245217e23d443a889d0c9e095c11687f51b0627f44fb82bf06020c2437b89ff1562327c6518ca1147f19c45cd49ff8d1208b44ff8c9f23ea32824ffc64f0d1205c486e89ff06fd27de3449245217e23d443b884510ea22743278257045a27f44fb8729061e28fc64a8ab188ce364a51fc22d0c82327c0b8837f00d227fe1948027045127f66408d071a16119c897929b1a221ee468649f793ee116c94949f7978227dc6518dcf08ce30524fbc7f118461c0c6104573845a09bc3618207079a0f1c1b6822d04de19fc55887f50fe60efc2e885d70cda10f42b989fd0fa61f642168d2f1b4227fc6b38d4d13ee36ea4ffc9ff19fa35946ce854511e527fe6488c8106b215144ff4a3386b2) (ReplayFast.packedGroup 6 0x3f7439e86b4859321b447b8867217e19c4024868f0cba199c11791ff05960d4c83287b7100a1ad439c906a851f4184256801108b600641308077015629cc21e942705b213943358065003e1a3c6c68d8920c61d4405f84cd099e433c832872b13ba21a47d982c3058e0b247ee825f04aa405c7c7828f062a288c1438355140a4cdc6a9850d07720f2425782ba86ab19c41bc940b147d0a3e2d9830d140a272c1aa8291051e227c42480de90d3197400c85b322251d463a88761899e41923a8c2bf05b219ac831868f095a098439586d50ea23ecc0278cd88ea3418c1268249048608cc80b8fdd1f1e281414589cb29c20f941f48a2306f227ba256c4ff0e520b64256875b0eda1334008845b0032098403b866b20c23f7483290630d1e1b543a8824318563eca3a8d0610cba007c3a891e52a8a0fb415a94e1078621a4a9794e929f11d468318f8f0ce21d8474644ad8e520b643358261095a1d4412a90611d1a3e3c831868f0cea1d864e182128ea30b64aa744ad84c24794187954e85b319ac008801f0dc6295425684b114ae0b640528a730e521d9c3a88763050e0ac43b08ab11771304e2e190a6977341847c78f250d1e19d401793fa9563098400f9545087e11040dd92e88ec319ac13090610d1e3b4c7ee8f8f20ca41ac16286750d6a23d447c90bf111e48ec17f8fb3083a093480b44ad977212b43b387611d3e03547fc44ad887e2ac425684410dc629541308bb91826177c30484cd0c2e338c74f80c31ddd338e130826504ba098c33186550dee338c15983c3038610ac3d54ce387da0f942264c138cc619541df83d10052371c37b826305652ee655884ad087a45245dc84cd01863b4a558ca5705b21d9c830843d229203547ee4a73887a162c6e34a578ec20b6252ac261087a509c131806e94171a2c51f49aba18245324b7c43d23c23e32270d05308be4182130c43d04c227d4367843d04c227d44d58d0714161f343e084e10fee25bc12580d918263f724b7cc1304c210f452a9089210e3ee43bd920706b21a6c4b74a55a0d2419c7d986990ef6481c1ac896faac221d2335c43d2089138650589ab0cd610f413089f50f821f346838c13004600640088441208a41a4833896f1f1e09147d988f309c214f42a28f251ece056c0ab840d2252295408f496f982610f413089f50f9a419c683896f00564b9c197886b113a20bc20c8183070519ae21e826113ea116c50587cd156225bc33585f50a1919ae505896f105e058421e826113ea282c3e689ab1a0e304c20c866b06a60e0444d889910da42fc21e904520ce47fc7d982451f1e00ac973466b82c210f413089f50cba116c50587c11356341c609940d156225bc55c866b0046006400881a5034e29cc2039101290e143488985f902420ca452b4a73887a09844fa8a0b0f82008c00c8cf102bd295e834891d1f65282e671843d0c9222e49f08a0b14b2295c558802300320d4c539815f1a16297c09789b694e71024054861929b1295e21e864919c6295c40d8a2894af10f432489ab1a0e107c51149ab99c610f413089f50fb60e9c32489ab14ae288c40c8a7294af206c52b49ab887a09844fa87db072a0eac3e48023003229646b0815b1a06342c5058127025626aa685cc131ecd341e609901699c725bc5354c13887a09844fa896f08ca304c8098ce30c9203243e6904f209a29ac3bd8465087a15f42c188f31f5e09147c5802b0cf24b9c197878c982710f413089f51a0e25bc3ed83a7075619246858a6b103615f46094d0b8cc6197432a866714c616244ae4d07887a098436789f5a3321194237904684c32ac413089f50ed2341c71c4d098c22177a683c43d19bb38d42318e3a93eb25bc4fa8a6a94ab14c42fb811893eb10f4130865d0caa00640088e390afa160c2c486cf1a061fac7138a5514be258c3cb921d13ea282c1bc8a29062655a4138911304520f94a924ab195623372681c3ab12c5244e30a891299c725bc3108a6a94af205451648b9917229c2527ca7114d622e640a8a78916b07ac527426192de10f455c845b192638d471c8463156238ec13083a71c4e338c70d824b04ae3854707850d009e1a7445c85f5149a14f4307844f219e22d425684af10da38f41098ddc949b293452b8579149d22e621e8e350d3a013c2318e3b0f9a1eec0428e430afa22e48bc4ce39c7210f471a84631c76338c3dd8e430a7e297c678c43d08824b22671c2e91c7210f471a84631c7609841d3896f19c615e42c18a570c1e10f4220921f0ad1338e1748e39087a38d42318e3b04c20e9c22084330f82390c67185310b8615a429f8a5e99c738e44b7843d0882293c9648a4c84c338e421e8e3508c638ec4b78ce30192390c29f8cf10b12309471c82611c3610f467186491c6a118c71d87db0836389a678c43d08824b2452b4ce392de204c04282611c3638e42be85891826206c20e895d0756389a609ca23143220545168a598c22304a528ca5918fe2942130ce39087a38d42318e3b04ae383c1258e1504c2389c4b78187184a107c32480c90f9a390cac98c9b86b23962612c441143a252c2be85830c42286450b80c9239a218ca39496f92de338c6128c9b08ca10f455c8ab1192633043248cf11c361084511873f01aa38f46ee84b105b133c64b78c25193611942318e3b19c610f455c8ab11926))))) (q (q (q (ReplayFast.packedGroup 6 0x364c21e9427074a138412a8f9119820a9c432865d0cce19ac2bc853f0a8241c47b4818b05fe3c9c196958907c627aa335c049045e10f4a13804f026a118c6c98cc105b2197433389c50fd256241f3951b130e022c747422f809229ac2be8a5f05b2098422d822f105213341d49392899b00640088076845f10f4220822f286912c620392f4845f013c008826108b6296416c86630cba10f400c801f19e2183c03b850d235a062c11783070e4e02fca59422f85b2004422d801904c201dc8d683ab045e012409a846308661ee43e0906f1e4e148c45a89a8845f098422d8019002201dc16c83a9278a013c130845b087a11042869105031650d2115c1430ad504d6027822f099a10f4809826104c63f6409a845b0032004403b825104ba05847c5822b1ec6062c790832d0706226c43692f705160a248248e890962295a115c43d1f5e0d5c0258381113242fc8f8822b20960b042678ece845f04d4024826108b610f400c8011208e01dc0b0822f04be095412482a71f163ebc9688f2103163d8c90a85f586ae48d2117c2d9087a17d47ec801108b600641308049009e509c03b8d83074a13841348433045e19ac2c1843d1fb2004400f80d503d63a2405083e7247a437c4d4466b8cc6197432a8667138e20a4a9545f5887a0984024804f284e411c12c82d9087a360c2708fd908b610cc0668ecf0cd615f42c18829087a360c28684cf0bea2942335c43d0cc6197432a86671052298c26785f58e6a412a270ccc108650b6609a8a28851f042c4c4422f8cba006487095072225013e024822f009e0984131843d1fb20374821404f8092013c130826504c604d422d8019002201dc0b0863d08663092027c04908ba09843ed9015026a1f3412e82510f82416c4b78fb120ba0cbc027828e826b0b64024813508ba138411782610fb64054131841b1fb51386024813508c60b64270866b054e17d43b686708beb0b6421e84e1284e012409a84631b26330420c845b088217d2270c01108b60064130807702c204d416c84190092098c3b484cd04ba09443e687c128861a546b28cc109c11a5620d8fa31f063f947f38359065e3962338c41b1fbd04d621e8135202619ae130845b003200441d58076826b10f433582d9026a1db420d8fd8826b116c16c843d1b02360c3358cc10a1a10640248441026919ae21e826105b2012411782631fb21f6c20d90128beb143409ac82f0c2a296409a8a4c89c3143467885f51499133613282608593107c16442d98092098416c825f04ca133421e84e108c610847ec44e188423f7a16cc04904c20b64810841b1fd2098c266c4cd08c641ca266c43d20a112be0fa81e912d912b6306844f8be618e217fc44125450b660248261083e0a9c13182c988423f22153c2a708c64062153c43d202508be21e822f208e11a4821422f88c6117482a40498cd6012427086cf0cd6098402484e104a23ecc027905304ca405c12e896f04c63f7421e822f054e568c3a28a2305b21eec8349179228e0b2216cd0672ac60cbc4f742c99446008c008835925b20e045028329065a05842018f25135e0462153c7cd0f82419c834832f051f45e41ac914706f908be130866b00921384132901704c6106c7ee404984c201241329017051e08bc130804904ca097413182d90cd60a9c1648f971f3e1cfc20e82ff0eae48147cc42ff8866288a164c22f20d60a3c11782610092099412e826305b21074164828b0e7e1b3c51194db13950b2616c9062854f0a3c11782610092094416c8fc31f8a1cfc20e826504c610cc3678a22851f08bc130804904ca098c7e78fff0866107c514422f84c201241318fdd00921f043e6826104ca094412e826305b219ac7d9869d051e013c831822f10e221b41538f8e845f47c411782c922f23ad42678eca859342642678ef0851f0b64831866b04c2012412882650f9a3ecc34e91fd10e221b414782a78cee0a2c108959b202d0a3e33582610092097412882650f9a1f047d9869d23fa21d4471889d0156008c00c8f891f363e741ac88530ef61e8c29e841b095a483a024d06100921ca414782d90cd6098422d865d003200443478ed320c619c4153844f1f66093412490171fba0bfc48182c90d2a0afc83291130eb60d4c835841d0d6a23ec03b889d095b05841c042ff8cd6012434782d920c619c439488f90d690b26394888f12060bfc34a841d05924192227c44f019a3f72227c75f061e0c2483282cb13790a9e335826100920a3c76982d920c60a9c7c7843d0022007c1438291229213fc05242a78ce21a3c394825504863f741538fb285931d6c8354049851e098422d8655087a0064008801f00ee41847698049050e0b247c7825504523f740629149014a4b04a8d42c980920a1c16c866b20c2418c1478ed314e610f4a138261002210fc220801f05160a447ee9149049202947d984af0bbe132c832872b0daa0b2c906890725190126335828f20c23b4c02482d920c61a3c008845b0032098403b84ad1f1e1d44474886722ba113c43390bf0cd6012416c906302c2098429e82c920d215147b381910316405c792917925a23ecc20d84cc8ea33b4c001802f1e4a062c0cb8f672516405c0e4813113623ecc39e84cd84923f72256c6710cd61a3c130825504863f747d9873d054d0b26338868f10da23dc1648fb30492) (ReplayFast.packedGroup 6 0x12bc2ff83e7247a271c46f8407235a53a44ca8117008210f42ba8a31090a1eac3aa843091bf0b5c02089c7096e48f438084b3095e17fc08b8655087a0064333801f12e202fc499912511ca432c46f89978f3253ba4cac62511d642cc400898387fe0ff44e94971a766265c40048df8c4a2da42ba8048913323948a247ab86260102259c2d709651d4e27784f5145d12ce2778a48822f010429c87ab022e080451641178f56045c411822b1d01045e2ff87ab0ea60b5c4e384b309ca077c31282010aea286444c857712f2045c50b41df80821c0447590b303bd1eae3a983e300821d7c3ad87ab073610ca403c3e313751eae020875f0eb610c4203893c8ea701043af875b0ea608049a98a288ea71d4c0ff89628ea7258c0f9875312e2201c4f34753804600443a987ab023228a4403c0410ebe1d6c955893c8f57186c47c85f7253228a23a9c4b300821d7c3ad80230022047c3a98983142e4aac0f389a88ea703d479744b3808214e417f80410ebe1d6c8c942d7808214e416b953505fd0b5e16b8041087e12cc3a992eb0e9e417a3a9c4ff00810b5e21f84e505ae4bac259c1f7132112be020853914f10b5e16b8a5085ff29e440c8a2885af01040fb89910e9e1d4c95582011451077e40083f707fe1c5c4ec40418082277425782d70f560bfc0ef42d78082105430c82d713ba008c00c81d511be1eaa16bc99505ae01044ee8807096618bc3d544b38fe2433c6ca84e7087e12cc31987aa932b0b5c33186550ded17ee2739056895f17ec25782d70082277433186550dee546c3f8843f0e2629ac305899513a2433c25d84e71b29274631689fe932b008c00c878b11bf16b414e45fb90420102273ca7113a21b9452444af895e010225bc1fd12c50b5e02082d7095f0bfc3d543ad8dea53820efc5ad03bd0b5e02089dd05ae0eb44128615081220341f287cb085d0eb61d68990876316b449c43ad8b5a0b6e0fa81ef12950b5e535871300810a5e52684b6808329c4020865d0cc61c9c257843d087e0a5c30485f119a6136c37182d700de433c6c380dd1a950a5e020865d0cc61c9c2578a550e0229ac53c84f9102a17fc4b681eb087e17e425a808925d61b8c52b82db132a242c17d88df21ca0ec41d6829685b710fc9758a570dc6265417d8746808319743318727095e277421e843f0082182426d82db05ae139c00c80110b5a16a403b8a3b0e2a13ac27b8a4489cf1a7400c801109ce116c2d687df00ee099c01490cf0be646046ec44e78b5228ea270c029056901065358a3f0081132e2d7949e8083132c331865d0e4e12bc270843d0082410a270c65d0cc61c9c53589c7149e12bc52a89dd0aea1c0421e843f05b6136c2fd8a590c4901060208fb08997293c53584af0996138482f882f095e198c32e872720aa198c32a86f520ae0c1c7ed873d14e1138625789dd0fb2417a265c4f309ce2912257c65d0cc61c9c4ee84cb14be140427e91010c5a18cc3318655087a007c37a8a3b09c2433c1e383bf005229cc2b887df0b5a10bca70942d03bf12bc0ef897894e7006400885ad00ed13860d684e094bf29ac32e86630e4e440452f896d127a298e1f390e68ae315c46c94a5f8cba198c3939101104629aa52cc8eb216626dc9d98a7894af10fc2fc809f0969295621e843f0c2e02f426d49dd90d229ac331865d13ba1c9c8808a5183d626da526c6f725d512de33186552a361bdc25b4a3f89f213bc522496d83ee07ac4b64a2387ce10aa4eec8690f5729ac389c02300321eac4ee8619082a288c4108712946f05f477f4a238f563a0250ec395279d27763d5893d83d607f449e47ab937a1eac1174823936e07b4514481d881220723d5c5af0a721fc430d861513ba27fc28689810fee186c3d58821075207ac0fb882293ff185421e8019087e007c8b384d893bb16bc9108a05099e277429c89ff0c2a1054ab687151475281605487c3102127fe27c84f5146d27be27c8c468e2b1c5482a89eb88ce38da4eec7d90f8e358240ec821277914e640e85388e2b10f482145398c2a14e2389c29d03a914e638a843d003210fc00f871309c6352405f4117822e14e24e3c5e5149126060d685f9219d179e2f385e5130104463cb85a70221262608585a7131108ae21e84410b3a184c11549c584660e54134498b931640624dec5af177d14e622085f70a712626220898893770e1495c498787c6261a4d7c41527cd262e71384672025261e18d8385069525be18d838508060db247cc8f914d607cc4b148f991f224e20efc1df134207c449e4907880e4e8247cc1fd131502464be8a2f0122270245acda51b46433a411c96d104626ea44dd1390c49226643481f71439077e0ef894b03b625e20efc1e503be24e2447c5f109fa4542434c22f2a2617cc27086630a0218f4665865d2315214e0f181fb13411d4649e81e912951b564768b688d3b00448bf8cb68d2b26440fa8a288ce3030c0638de08cd7379c0698e6289c326440ee89b685ff06b42f98b9a85b342ac37b42a78f321faa130c3e30f3108be0248a3a826b27fc7f5404f8c0e15aa024c0190022116c1308077045e0b64130804904c64d02024c22f087a509c0278049026a118c6c98cc105b2006400f83a510ca138418382a70c0e46b486780bf0be63b54a8d80c31d1d0a9e024813508c60984027822f05b2)) (q (ReplayFast.packedGroup 6 0x124c2f981ad0c12177c21e809b133a12de0728ac509670edc853443d8be612d2210c5130b1a14c217fc01105720ad403e911685b70f241dd83468457337c6f681631bf9077e00889f9196d065600691d88047418c746849f20a5007e084937480230044535820109e9006646a88c88023077c00f8019002229ac38982fe8023007c21e8023002221a4a2181950c5a189c11590cf079a0efc01485a90b4228ec2b887d30fbe0d2408f90a70d29065600f819505b6252c0f189a085b7139c0cac0191026045c00f94430c1a12cc8674019896e29ac16d85f3035a21a400f81951296214c30690cf0b5212dc5358869003e00640088077084228420cac4b714d60b6c2f981ad10d2007c00c801103f61d4430690cf032a01dc4a78421884218cc6d24195896e065216dc01f05b625e40fd893885b7007c16d450785fa1d2a27ac01f1451139e4db81e512c51386305880a884310f421041178b92174431d401f803e045c25b8a6a899b0bd4114c3ff2699007e114801f09070f9418690de833b100c0ce4385870a44a2220c5ff26c10a5e1f290e68093101c7db401f803e012408b88f8833b0e149724041860e288a00fc4cd008220a408b8a6b033a0124008801f014a24f41f380230022241c08f907c8083133408b8a6b052e0104183819d0092045c535871303fa254c49f895d12aa259ca81894080830f9c020819d07ce012401180190022007c29c907d023e0e748bb842b080e02fa14bc7131171067602485f7035a0674867811714d6185c49e422b8032004424180768453045c5288a6a8083010421e801f296a50b2024c22b052e012408b865d0caa004400f84e1014a4eb41148441137a1432270c22b099b067408b8a6b1302185c5284441874a0c4c11784330ed253e221fc3ff114d0a5e1d28405060e288c115c991022e07dc5354049852e0104115843d099a012421f822b0caa199c22085f926de432c4cb443f8456045c5358041087a494c49e404980920a5e11586630caa10fc14b44dd8d9e1dda024c0490456010421e84cd8022007c05092be809328ec024822b0bf20f9c26680190c51133608b8a6b09ea1b3c38a422f87ce4aea115c11714d608ac3a9822f28fa415a117c6e3008208bc27388290ee908be18984e68457198c32a822f0df208ac2fd44cb85220a247f944bb880a43b2216c6e5274d08be02086630caa1bf4414943c8457045c5358041087a10fc26c919509ba185c21690ef23ca122411586cd045d08ae21e804109ba465421690ef23ca122411586cd022e29ac0f385af12a613b44ae442d887a010421f84d90c2e08ac08b84cb14d508be4d384ed136108ae08b8a6b0d5a28fa0cec041087a49040ce8049045613ec51d422b89c2140c117819d8ba217243f88117099a06743ec85dd149e22d20cec4cd077e0f1c33186550456067421686f6833b08ac2f384cd00520efc1e3843d003200446cb84bb08b6067225dc029008236646a58d1b1b261cac14589cb0a0e2702115c5e7099a172421f822b0eb212ec34e951a8eb3198c32a87670ded1a761df85d1078e172408b8a6b087a006485392270ae23e4c0c781fd129d08ae11584cd0bce198c32a85070dee365a115c4cd0bce13ec21f85e70b921b8c25d951b077e00641158629a44e429a115c43d0455179e2708313099a138402086630caa1bf42ee88290ee117761df83c70ed21dac21845398022007c05244e18cc6195437e84e71b2d06762b8819d049a10aa266c041249d045e020843d087e21a408b86290c661362257c3d109c1045e0208869087a10fc25781168967010421f843d10d212be31692bc890f117c2368e34884317746c1411790d2008c00c81df0b2a10843138117035e1e2c867815b077e4cd208bc8690842189c0ef85a9099a165408b80230032055c51d8487219e31ec4b14487887a0f1c1df85710fbe10ba210c0411995045e08b8869004600442d685a102350b6616c86f4822f0f9c9c88116845715c451d411787ce429c0d68869008210f400c843f003e332c30484e30a02433c05f8a3b244e539c3ef85708123209c31d4041812229ac43485a90082209c11586091476024453581170be606b4867863b008210f400c80110eae01dc2b843b1881a075208bc09114d6045c2f880410a12334c3a791ca822f045c1d88041012229ac41688690c5a189c3af869d219e0f1c1df8430876301040488a6b022e20b400c801f08424ca47db8407017e0ec2210c041022e198c32a86fd062601040488a6b105a21a43bc87590fbe49ba08bc11714510ec621e843f22d90b5e16b841f08363fda16bd03508423f32115c09114d6077e2d68868832b29ac2d48868822f0244535886903f607d41d8409184020b5c08b84b30122065400f8011014628544bc808d1d1506560488e810122010429c82ff131202440ca822b1045065616b8a410122080450b8091096612bc2ff81df143215dc312409180821c5c25b85e7102602441d494e714a102464b682d7003e004405185e7102601042598117080e185c7db81d50c4206542438090832b204c02084b7032a4e4a048c04901223a622f3c4b7096612bc2ff82d70e02237c2f3896d0c2e16cc4c188011266239431285750092121c0fb897c890f101c25b8117008210f424287ab090e1d54a97843291bf1c0416b84b3096e) (q (ReplayFast.packedGroup 6 0x1a440b6835722962fa43818be48513010c01585d1078e3e4c2e885d70ad60f1c1e6836d00520efc1a48a030512191c69b8dad1a0a05b497e464788c6061c6da8d3119fe191c1ab857917c50a2633184630ca900ae6c9828904c600aa331cd71065e372a32acdb5065e359a314c35b19e9036e5fe8b8d0dca300a015cd931b4a0a24021802b0496036c3e68ca681b7321c0148c8519221fd43f983bf078e0f343c4832f0692036c3e08ca881b700443cd835906de278c06d402b9b2636943ec802b06c700a468d402b9b260a246d28043049600ac1b186290f82198c3338dcd1afa19546a1466780561f0433183cd078e0dbc01483bf0692199c6b88d37065e0d645f046679aca0624697832f1239198e6bb8dcb1a82375c9b98841240d1956973884326e518a66c987cd1b490d8e55c8d930512369402186a30f9a092c3fa87f30f821b2c8ba91d70a7a35946ce8da111e634ba144cd9305120d8a2fdcd65065e36721b1c7f300861fd40088f7d01b50a266c980431b4a00a41df83cd05121f341a442899b4a010c6c987d90f821f3414483630ab7352c273c41b1ac90d8e2eb85c90a620f1c1df842b17de0f1c1df842b17d627943f88bf90ba20f342eb83630ad22fc42bc8dcd0f3e2f7c128956e86c71b2c2ad428d8fea516a144c7d906521f3413b80330b92175c3e082890316038495442898f9a17442eb856d09020a2412885d70ba215b41e683c706e20a341df842b0052139c1b18d1f19e6344c35d841b25123022273c5d70ba215b41e683c706e235c467c8d2b1afa0d7c2a18c1b05fa30221b1c5d70ba215b41978dcb1a1a35046eb841b06ae150c604428d8052351c68a832f1ab90a262eb85d10ada12042ed87550ed2136213bc02904ee345c692833119c109de677832f0666339a0aac0290512345465982911ab5036e361922c81b300a4138406980fa34f2021c6291b26036402180690c5236940aa80da846301dc01981c482ab131c01487d10f8a19cc3318213048e055465f8d43051a349a0aac4c7048e19cc014868d0d6a23dc118886d02aa344a123c7351b3108c633988f711ea21b485f923b005232e496f84c91985084e02b83ab2955036e6d280db008603643148da50fa21f143ee86730ea223d48ae8213154e350a109c66300521d4447b88f510da42fc1098d1d1a624bc491d91d51976334467f803100a249ea109d15d04264a8469b4213805214fc8fc8915007e0eac68994ab02ab4bc465840d980860ba40348da500521f14126821301b232146548c970cea1a340aa87dd2376327447a853f22ba457a109c3d1078e0b8c33340d981b2010a0aacc9708c61a7206dc7dd0b15032e2e883c71a79010e6a58da500d2010c06584290fba1db43e880db02aa190412f8c9482ab1a442e883c70d7223dc47a886d217e055469e8f9300b2097c65389d518fa03840c6886f0992325a0aac02b190623a415f912281b7369403487dd0086036c0aa82471a6d0556237824704be321a06dc5d1078e34f4123825f190e17ec64484c91a61010e01487f11a2a10a43ee876d1a3e20bc3e2861b01b6091c0218d1281b700a4237825f1909010e0148d270ba20f1c69e825f190a061402188b709923472034cda50dee01a4065c7d10ce501a61098da50e76195437b823101b6010c1bb80290fda032c97d88f711ea23f443690bf108a320c1fc87c51a4e31d4015821511d201a418c8837112a0d8c0b987dd1b99032e37b873b0caa084c06d84e704ee055437b873b0426036c348820510da032c47842778caa28e20aac65504621fc43ce8c5081973694356873b0c52055432a86f70426036c3f88c510d2200a43f686b911ea42fc641870504ee36fc6918c730056085447480cb07ba4c0a118c2130dee19546d286290d5a1cec0aa80290d2a348c69f8675008608c234ac2130dee19546d280290e2a010c35b86950f8a349a06dc0db1a691c5639d8d3501b6084a35bc68b0052010c92290bf11ea4ccc34a87d11a491a5633a823084271c5437b86551b4a18a4356873b02aa00a46458c99190e328c64287330cea1d4c63c80110052321434886b711ee21b4109807d11ea42fc64c85d10b921f1465491d519021f443ee8ca70c6e32744ea861f18fa28d434a4213805232142ed85c918ee00b410988e919420a1c3b294388e2b1ab438a47538596011c45d471584be352a37bc6ad0c52355437b86291b4a19543ee8dc71b7a17442e486370c3e06141d58aba8cab369431486ad0caa35543ee8dbd1b8e11ac37bc25f193d19766c3846d1929195632a8da482ab1bdc6aa8d4f02aa11a438a41558dee35540148d150cea34a434885d1078e1f443e286b91aba357c47b88f510da42fc4ea91d519ca33dc070818d0cba014c1ca886f02aa353426b90b68def17442e487f108521d7437b4751a5f61ae43468d428e771ab41238d4a8e2b1f746a8471391c2364a37bc7dd0e750a36978869113850a260148289051a3482144c28b051232f2333c0630d5e199a356c0dd1b0d1a763ee8c9c8d2b00dc85c4667872a444a331c2e90cbb00a413546558fba22ba314c7db1b490a361468cae8bf734dc0c28c868bcf132469e45dd8ba20f1c7c94539805209a227ac03300a6062c03b44e791ee4bea21ec0110be61824059843d078e0efc0ea88e72172429a21ec01109fa) (ReplayFast.packedGroup 6 0x9237bd27123a51ba63da814929891b9e03e803700211aee85b83b7038509de32c838b0636196c32782768d731ebc86446b784f2438c1db82b48d6b1b5c353804289bb209c26e44b5813612d221ec4fd230606b424986090be216a42ca85ad000a10f42ef926d238a4a2c074840d29f91ab630392668a6b4c6c2d085348023004485c469d802221da34ac01129e51a3600895388cff00448de46738022422a336c0111f81199e008939e8cc70044774465580222ef2323c01128a51906008878e8c530044a8445fb802253722f3c01124c9177600895848b170044a6745738022542a2adc0110e351566008942e8a7300449ac44e780221c2a1c0c011101d0df600894b686e30044a2c4365802251da1b1c01129110d46008836485c700444ce42d58022513a169c01122150b160088924851700446e0428980221ba213bc0112801096e008870c84a700443d9424780224fba116c011221107e600886e681b300449394045802245f2021c0110cd90096008802480570e2c89440059b4a010c0158005008a03643e7822d0c661acc01487f104d21db4417841903f2094c6b241f98d6600a413687c31b420f341e3836f077e0d242e884f50332075412381f90bf60d8a129cce9005205e49688d1a848f28cc3148d2a845b1acc01485db0ba20f1c1e688e1045a47cca46836f0d4e137c23f826c845b1f3c47083c7079a0db412d82471a56350c69a8cf508da0d6c64380570459091e47083c7079a0db412d865d00ae08b45198ad51af908b601483cd077e0d242e883c703aa0db42e4822d0332429c13b8af903ba2d22116c029079a0efc1a485d1078e07541b6825303f32a740f18b4882ab00a46be8d27065e375a06cc045000a00ac359804300520efc2e883c70b9234f47c9826d03f2064c0e18abd019707bc58f406394fe2ab40f78b0a808b011401586b3008600a413880d9000a17441e3806303263e4a031c04501b2091c6d28043005600142e883c71f26018c01487f507a2176c1df85d10fe2032ca6a874f0eb60ad426d81f902aa2e7a065c05500c6032c0fc85db077e17441e385c90bae489c88d842b09b218cc21a41f980624a02022c249008607e406c8da50056001403187cf0bba08b401480451ace34746da8db719d60d4499940458ce600a48dd88f711ea21b48ae8045190a32448a68c7c83f33694021800500520efc1e6824903f21f3c1a441f9800a03640fc8da50086001406c87cf0052346c2fd8aa11aca060c64a41f98ba20f1c0c78f9281b33694021802b000a018c35980d9049215c206ccda5008600ac00280630d660364319871281b30efc02183c70856010c0028da50f9e036402a81f904a7489c13b41f981b23694021802b000a07e435980630e2507e66d287f1105e00143e78029079a0efc021834900aa1d8c01483d1077e0ad42e883c70b92094c0e18155170e2b940fc8b8a84a700c491392e1214e094a06cc04301b200aa123cda5008600ac00280630bb6174412382d505a5091e0088da5008600ac00287f30fea082411b866d048e0a246d2804300560014031924085131acc01487cf077e0f1c3f88633085620bc3b1868684a7075422642478056010c11980051b4a018c79f8043000a36942ed83bf0ba20f1c3f887171246136a031c3cd23c615641e386af291a0dc487e8063291a484435980290bb617442e487f10bae51d42ca806904e2489c03b8031223624d2034c307061220ba002cd8f0022091c00282090056010c2e883c704a60d8c33a8d651b061a3c8dd88f711ea23f4436915d108a453491f879319d233f464a803300be038412480251a964bc40348cb884a700a468d8005048e00ac2e883c704a60a24394867f1b321ccc2f38d868513313c03191e30d5e0c2488985d727ea2da206cc6b301b1094e01580050412094c12386b300860a2401483d1077e0f1c6ce8d4b0d0214e4145873d056a2e7499f84e717210a262e883c70f121f9c8f98f92848f0014104802b0d66010c6d2802907a20efc1e383cd05121e241a48d65115e162c263825309921a1c3b18d8f08de325468d837d199e09241978d4b05c6091c1628bb4851308241c082891b3a14e4129858a8a731a046cb43818b160df62b988ae85130a242c54351a23a4532144c641192a22bc01483d10dc60efc12482b523c61abc39580550d660f1c2e484c905c653e46d7828906fa10ac853835109fa029c0aa855b172d0df62828351877e0f1c2e4842b214e1132144c3c7079a00cca0b8076800b00ac3598043005209b42e485db1b4a0014144876d061e0df40158351070214e42eb85d122360c4c31b9023189914e61df85c90062429c8d7438189ea17721becda50056001414480cb06a31db4457428980561acc0218538800b00ac0218da5051234bc6b2800509ea0d8c1a88ce9229a0604196886b113a0dfc1ac87b91b410d4627a8d711a6e33b48a6832d10d622741a883590f7237321a8cd7106fe07ec1be40059b1e34bc6b28cfd02ea0d5c90a887506a222741c087b91b42150c0f48004851300a468d804300561acc14484f504ee1f9c8f9802b008600a41e683bf0692162c5fd4289808600ac14483c70ba23e4c45784c70c8e35946978cfd0d2205d41ab92dd10ea22742fd837e8c8f0f1c1e6836d00520efc1a487f11ae234dc68286631b92)))) (q (q (ReplayFast.packedGroup 6 0x5560aa8a6c841716a4a8942098402299a0aac155144a08040fd8a67040e257c9e688b482ab1994533830d1012197c32b82090cd208340fb81fd03d61ebc4c6895f13660f9c3f683a5235a48f46a9820b21b61e644f88a5b0f6e281c53a879f02a9202620381eb136519963d78665080e26cc0f181dd12be24944c647af835e21ba332c3070cca29d441289ad004119964ef86650cbe195c33487f70e061c9c4ca8809136602b40ee8cdb0f5e26324cac82b120e0082437c1ad10dd26462d595128fdb0fac08487ed2759262610d94e0930708b488749818a26163c3078455125525f611a903e92f3164c8e74975816e02c4012862922d125ce137803504d125c694d911d25cd1d8e60981d48327064c3b1496d98fe478a4b4c4c905c1259e18290d892c70034004815a92bb206455b41659e2e059471644cb899639e225ac1b9240511ee2fc84b480831014020421388f6084a483c3e3120d0dee1bd918c8c6b17bc31a4441902a1102479c31311e5214e2f788528a770e5c29d46ad8b1a1ab23b4c6130ed10c0e1f283028ecb00343b2438588060e12210c5ef0841073630281cc8d73207c35c44af877e12ba1b8c09906e12566a5e944c86c30fe41b04955835e521a166c3f90599254e0d88e84929f0f74995494b9d46526229cc60f0a7119fe1f5867e8ccf139c3334941854a46fa49fc67b293524f6189933e92730e7ca354363841a0d8a172c40910420b9249ac5170a6523f647e8a81143524969e680208417082c10687f108120f52491c41307a9229e20988a6922b0e8401048a78e4a0b7a44ad43b03ee07ac4b4480f8bfe133237bc4510ded1d9e2c995128e0b023c9eb4673a9862042207c2bb0ece0aca1ccc7cb0f7a0d32103c1f5131900761d5880e802f164c31e400f80d208240078017041a081c00e8915075650247be86cf0e0a0e642078673264a0d340c5836d112a0d6c3e08fe8881f1f347f4439980d224541d594090d9e22d445383990f9a103a453c7c1081f0804042439980d222d448a83ab28121b3c3828f7d04120e640c5837306b60804500439980d222d448a83ab28121b3c38286d11efa0e64417840f1246229c10089ec9247081c7e98f051f020ccc4f8489583ea25ca1ccc0690e0a058444a839903261f9248ac9150742211248ac069116a23f2207c209041a103cab748fd92b207fc4af46358c0e163431a42cf8fde09d438182ce91771f2c6b048959fae08241038f551f523e1c787804b06ae0cb4017891b224e40443dd900e8e0b225450f82fb137d0e6603482072b3a03244f48a0d1e7643547c34069841a081c03483b711760e741a491e707310d6e47e835b0e0a3d221adc35f06b63e8247ecfd506b63d4a479c3a7101d22ee0348407136601a42048a7500d210144ef88bb0fde06ac034840307de27c44e685b5140d22ee4968605004222ec4af81e714cd22ee9a9935510264d84536485b90b64c7a429c59f10150e661cc940880d30e9c4e6842b07ae0f8c1f3843313e25024367898d14da06a44098209041a20ac41087c114ce29d4ab785ff140e0c6421f89df00d207844d947718be21dc2010c85312be003c42988b5002e23e403b8853116a195c33488f30f32003c010811f11fa165448a87df0f8e22ec48eccdf045605b448bc1791bd1245645a83a7206d23f641583a708661fac13188f691f3140437f48f791ee05ec0c281871bd923de4fb8e2d02f237d20b7c16f11ee05ac0bb8efe91ef05bc6fa81631c0923ce45a88f18c124c8a0b7c17b030a05bc6f448e1830605ac7ae48df830a061c71348bb8412005c010820d02ae54040ad48b9877e429a45bc5f32a2522d6429895f03f6289243ac1fb03de25d2434c5ad111d214e429887510d1214e4298869075616b4332865f266e44044f88a6d140e277c1bc81f5131a17cc9c58a750e4e1c0c80e48af8cca195c85583ed0dea46e2453c379140d225617b82fd139121de262921290eb07a44d9485390d20eac2d686570cd2209c36788530fd61e648d581e903ea25a2434ca25075616b432b866910564d0443482630fd618243bc486f931a07744d94869875620ac2d681a710d24d0a335c6710cd521a600780210bde17cc09048538b5a195c0078669003a209c367863d28121fac284830f0f32029490d48458412003c00b820724465022421c5ef0b4218d2420cdef1e421184791482382da3bfa407c6cf281114ee0a4853a9017182428086348c231844a9f406980d24fca3f6c00f003a028496180a48f670edc1b647af87ce436a3d5c0710432099a3cec08f011a2bba3c9c7931c063d6c0be8efc8f271e4c6f981711e291e4e0b381651c551e3e009800901451bc630784510de11de699187988ea31044936471f903e182c3d685950e3e4e2c31e85c50ea11dde208871a85d70bac8b0477589ca47223b8c60909fa18ea3afc3e70be63d143af90a68ed7185c85b94bd05a501061d380408ed3146c0a6856c8ecb006c00a86728ec7528c00692e08ebf1e2c37387088eb71144a1a475984f2024c05a93ae8eab488426780a88ea70e8c0d14751898e15a23a7c60b104a1024406473b8e4a441a38fc61110151c6e306926d0022075238ac5010c791c4e2f993b08e1b1c7c38c80428e174b9c3bd8867122e1e8a1adc35b06ae3e9a382cf5306b23d02036c07300da) (ReplayFast.packedGroup 6 0x148442e8713131d0ebe290847110ba265c4aa8575075e15e451e871312f50ebe290847110ba0ebc5308713130914861d78a5d08e215ec3ba8a770c06265c2f586950a4210ec21b874f0f36151c46d88d3127e258429393cb01ee27ca3bac1c7132e25542bc8b688af726d42388a770d2a1c244aa84a912b6133c2e08437208511c634a899708761fbc3ba8601128606a42f588a511a211c42bd857912ee269c2938525024a1e7c07780f70f121e2c4cd8987133115ee30087ef122a236c34a899712aa268c3c5812512ee260c2bd89fb266e2532238c955038e2da44a187750c021fbc4cb85eb0352076c45288d1117a06d42e08695087610dc2bc847112ee269c2938065024a04bc3cd80ef126e0ea40cf494390ba1dc44a187750b821a5421c8a47131e4a3c3468089136a128c0d588a51189250e42e8695132e17842f486090ee218e44bf868d134a078c2d689508eeb0ebc52e45c18d2a20ac2e085e10ee9170634a882b12aa28e427291c909ca18f42ba85c112ad24de34a8997126e251407b819d1285255e2f88a4709d229dc34a83b314dd17062f985f1137213941d785c10c0213ac52145c18fde1a544cb83af087610e42e088d50a4e26ec092878b12ae26144b591a7025224da4abc997087610e43f785c111aa14943c4852701de1a5407980f712ae269c3cf91a71286261c4a249578d2a0ebc8d3895693771a544cb83af12ee26148d380f312ad26e60d484eb12fd229621d84390fde180445249b78ee2292a4d3c43b086e269a4d4c6270be64a640d687f109521304295499f8be647224cbc69511e2294a4bbc7ef0c02265a4b2c5e90946006429343af8b2a0eba4a4c45700ed251e415844e875f181c1d785f30c72217641586958d2a289a426c5f326d10ebe447869512aa10e44d48965136e25dc5078a1303de0774275808d1292267c251814327ce4fa446288cf082202ac442884d10ba275c1d7937d14410ebe17a94ed01be0ebc0328947036d26de4c781ef03ba25848d689b492cb1a544db82e5132625940ee91ad137126de4bb8a2b03de07744a489af133d26a64c785ed148d25964b28992932f10ec21b899693433b242ef495ba442135c7fa48318b4220c234ac6951352256a34ac9a90d2a26840fd8950936708b494849a1935226cc21e89a0936713f4409898d134126c600285de935b10541a849a98b5a1a544478a468ffb13948a8469d87da42a404990a701321a7234ac7fd26fa1a5453749a7922a4bca4adc96103ca26d23fec5ad134207ec34a938112b51a560f486948e0b03f42f3469583ea263c34a89a70bd2294c4aa8a3909d21c144e7910d03f62582382c6e5011e129234ac9b503ea263c46288cf2166220c34a89cf0dca440438289e08d2b17cc1f690a90126429c04c869d0d2a27841f7841514ee205c381948f0ffa29743cd8595045a1da42b949a792aa28e427484390942128c37280892152273a4d0c98f03e225824aac50112a9257e2f983ed21521b9c853495592be16a44aa89b52306263a4aac1f512a926762e29434932f245446d8548932b236c469852692ab14044aa498d8c1a17cc31d496583de25924c1c43b086e1e7c2a6497588a24864a5749678f5a474a4afc5a92a2617cc0ee898e92ab1bfc513494781de068249fc1e511a610ec5298a270a4e076c0779327131d24ee309935a924b09e41dc8321056a259c01c8024922b10e421d88a2921f13f491448fd8e92243c9d948f380ba475a265d0970995046e01b9551023522d61808d7a8bf718342fd81d4915f1b0c10b90ad127e34e413e879100850be61ed82f8912b185c24985f905a612dc1e383bf03aa004485344b7835a12dc2ef48758a8614fc7ac486f87da070a173c3c105cd138640f84e0908b16b447648098c1213f492847ed9eb23d8429f8f5c8f5f1b5ca90478d806201448c0820729551dde199878d04291dae34086d90085003e00789828ebf003c4ba471b801e1daa373c00f0dcd01b6007806c8d6b003c35a470d801e1c3234ec00f0eed1a56007871a84ef003c13b443d801e10f2346c00f0ebd0bfe00782fe8023003c008467f801e1a72334c00f0d29199e007868c8ccb003c33f4663801e199a32fc00f280d195600786628c8f003c32a4641801e191a314c00f0c8117ee00786288bcf003c2fd45dd801e179a2c5c00f0bb915ce007858a8ab7003c2b94559801e156a29cc00f0ab1139e00785388703003c273437d801e0e021b8c00f06f90d96007837086a3003c1b242e3801e255216ac00f06a10b4e00782e2858b003c16a428b801e0b4a144c00f0589096e007828884a7003c12d4247801e094a116c00f048d0826007822c83f3003c0fc4207801e0a2a06cc00f01b1010e0078042804b003c012404b80964802034c1bd037e0edc010c5c303a900763d68810801f0824103802100d2186c007801d11f908261038069144902461ff90ba8043081c5338091004224549e68844801f01a404888af0412003a32bc5f3269d01a6048806911e622ba00ec0910039081e1038a25074e081c512809100d20f94219842b080e20ac44a420d84ea53b2104ca67144a206c536415587561fa2048c09106260552048c09104122892048c091040e4e040aa4091841a24ec32f85f302aa183432b80908cbf083443a89468caf14140aa420da6fe)) (q (ReplayFast.packedGroup 6 0x50c2ce83ab034a01c4367830f0b3a4fa40a186130166179c28d932f106a15ac2c584d70ee526d61008b1692ab181427884cc92a30054004811e9287185c97182e290bb031c7114781813200923b1c5af0a19187e3d2855886171e0417cc0e90a3d066e4aa819b05f227045d582ed17aa0bec1858c6885f3066c1748c3905fa0bc46348bd512ca26fa168c2e926a90b16208827907da26a4167885d058a1774a6990b6859f04e407e87628337066c4da89428337250c4e08bab12aa31a40cd8b31059e30e41688c6b13a225441f081a913a21c0c1ff82750fde101c384933701563074450831917fe0f8c9dd42d1859e30e44e08bab03362cc44a1895505a2187c5ea42d1811627344e893cb17fe1d3c3cd84a90e021e2c99b812505a23072167c9c9033731a44a189c1175625549e68bff059e066c34683e718d62dcc17c89cb17a90be6200860503561fbc1ee82750e0602b445080910632204c70b8c1c859f27045d5895512864f345ff83dd18d230e40f48b73266e30741f88379127e31ac40b82f9115644041678bd49287319c4e389bf12aa250c63389c313a7101c4e7c8292779250e63389c7137e25544e08bab18ce31a44e78c6b1286274c5318bd493a717fc27c870304ea4e9c04886e5015a31545b981f711462cc24e7cc67138e255440e89be939b02ac056922116e5272e20293ba938325544e089cb139a2cc44e789d183ba2dca4e7c3e5080e4eea4e6c95513824d1c4e549478b5a251a4e5cc39138225544e581e916e5272e4dc89c983ea2cc24e3c1f71661255e38689569383319c4e089c383d62dca4e0c955090626fe6338201187126f632992369377014c0af49b98be626a41f68207214e004c38249b7999a44624dad37f12a926a61f694f4934f1f3c0d349a59026268e381809093371d4c878498f8752535c4148407131e0f9c1d494d7080e53a430b8351216e041c038942320fa069c2e380390fb2521413640ed812617142f385dd01d90c2e185935493330c3cab548a38c2e2b742fc85492516228c35d42a18752101ca2a882112220df41a886cb22790a6e14d82a107a9265e3e086cb0e1a20424c9c5c32845263e28686170b5e01d436890b70992122a4c3c107013241f24c2c0a12231259638b850509b925565618965158625540f781e316621a345b9498382b6252c07092688d3b1fcc896464d8be61a72145c28b0c9920ce145883292ff49740ab497b8f221e541c042d98cf60b624bbc30d071925d655480a5233a4a0a4b5c5a9101525960fd8c3892c31264a6849578f7220424aac95518cd14e6a5f853892ab07f45614951a2022f524a2c40910424e824a1c81518d111c64108470927f17cc2d6938a8e274c9c2f981ad0fe2182c254874f104a48bc38984c113524eac2ef493b88221d440ea8139058924962f98f45214e00dc2fdc40d0bf601f4936461584b62492010d4bb21964eb408485c50126177401083c101da179a1c6c403071a288a1bec61506f92036006851e86fb20343d2837c922b0e8ca3148c590561dc245ec8271089228e04a85dc8ce7207c87f461f904a43fa301c82b266915fe2bf804285170a2c0fb86028c231b3c3f545858f621e9c02145838722492a2bfc51914c911ee0a18610886f184c0d684fb09261bc42ef847b0a360b4a1d7c4070c2622f4258428b875e10dc5344145828a1d4a040c1b9022a0204373828b00ba24ea290c7170d29114e2a1904e83b3184c11681d8887719cc6624437931e148422984370afd10e622b8752886f294c2f185850b0615dc4b08a3914ba10e42ff87f70fde11442818a6f102a10dc48a892d26c227840f59465136910de1d78437035636e44da91ad105d10e62ff87ef0aea10ec21b843908a21ba450483fd0c42251449688a30c3e369a2bfc4530afe14823a9c095013600922c4c457286915fe53b8a530aee2974462875288a7148422989b50afe079c4b0457f88a626d491e893e88a7114c52e857f12c248f44a144538aea114c51c858912c207041db93e6929b01f40d09469006200924a2c7ff10021e6c380897488a7144c2fb85330c26144c082811501024f64116802508a624ea040c6130a2617dc0d681d3216e1aec11683c70101225613a80908a9302cc44a45218a42180c4a2854914ba289c8d681eb13692516100860291b305243da93ce918b07b40ff89b5135e258245ec6e703a91dd6a5d82d28ea729741728a26862320a418892aa8bd7050c2ce81090ea515ee28d814d02063e522a4c98f0a4222f41d7843b086e291c53484ef0bfa17942bd80ef0216294c29385eb11a2022404788d9139e15241f68125040207ac0e18a270eea26d22bdc3af14d215ec83e89428af70ebc53485e50bfa13bc21d84370872022425188c511b21524092820103d6289c2bd89b4927f07b451348bd917a1482452c10b03822b7445248bd8c0622f44da893f12870804513493f95ba24de2038350917b07ac30148a5a4360ee404a945f0bba00941db85a728d2074242ec411058a0742290c52112c11dd620380208d2b20bc0424603875e29a22e0c829120d15ee2038021253114861d781fd14d111c64838366875f0ebc290847110ba170434a89970af6264c2f9928f2532022407789b70bd710ec21c89648af7217434a874f081215ec2f587cb272917ae290898e8af7) (q (ReplayFast.packedGroup 6 0x29b461747778cf21dda554c3e326692a2e095812916a12a162219124930304ac5ab4387870e4dc20f9c27f03e524f60fa8b3a9117101c186888a841b206462e41ff83fe2eca0f3c6e518850786106910103c2079c54641ed930218a20f0c1ed03ce2adc10681e700820782445c3a7144507fe40c8b9883e7102c8b841e783fe079c0f941df8052077a3bacb6510322df20f9cb65041a01040f945e59676205459c420da31e0b9410644a78dca13b425388812719083610681fd157d0836554893d231e07f42f284b101562b340368acb088224c4445820d152917960fe8acd03fa24f43ba85ff03fa24f40368a85155a186c54544a78bca239446684a6955b13b42164aa983fa2a6a49ed18f1382101c0fe893d22812a160f58a8483c3078454141f383ce07cc5704aa78dca2ce2550c3e7273506760ce811c953b07ac54645b587fe1fbc2da493d87ce24f254cc08f159d2a063728a9494ff1b945a04a6d9036316a513c451144d2666022899894d306c4ac0478d8f1a4792382c1070e0922be1d088ae868329a4536433786820cda53cc5f3278528861f49376803f0e7c00f4965875643da184c30912c90836177820c92cf16644b3480f902a203a1fac3f5144129de2f98990928b0f8c4a248b584f222d213bc40b04ed21de307887686ab1a2c1aa436585620d9229ac5ef0a6929d63048d848e0f1a4c383435d8f6a0d7242dc27510b529ce0798bee94df1b945374a718dca35aa37bc22d03a90bae1ed82ea81f703ec3d886f690b70f840d4831910b529be177874694db29b45e482fb16fd29b617a82ed172d279685b83c313ca1aea535c7d12a59126ea66879500850a0e24d828294d30bf417882f71705299e26b801d105d08861108686944f16643668a2694b31f143ee856e946709a4137803500ed077e13c81de8c2b28cc52c43cf80de18541e748398f0620e236ec7f52a2103ee22892b501f51ac63d886b081f7114430780fb14a249c436e4a619db20b0c7594a5f939628ba36bc6d70d3e1d34393434f8d020d3a52ec27d253d0c8e197959883bf08e419181df07a9296e02c91108c2b1b8ca184323864608ec30a4a598fe2342252bc67b2a51294e10c94a085b7085c16d90d284f7144c52a8a5300ed021e13d808694ab00cc2994a5380a6015c9ad4a5188a24492527c60f03aa05341694a4d87aa28cc3c1856c94971fcc37584ae925717142e1892a946b1fa451a87ea947b37e47198a3d2075016e02d805104dd292632792b0948f17645194a45a62a0ada521d45121a529063c794aa947f0e9c7724a3d82fe3c7a51dc5e5157d0a9e3be82a6947313042ef4a358d0a161236ec6dd0e4d27368d0805913990ae615c8683056528ce2eb955d07a928c62ed94af000926660128781010d258613d896092931d6c4a4943486bb16143c1835c8d8f1b1c4cc4a2f8b361d6a516c46f1c6d28ae515881b2b2928ae6228815188528a62e2940287030e0422a84d8944f140c2424a258a2615a403091ec94430fdc1f88b58943f0bf450dc2f117b5203e27c880e94330bc457a4a178d9655aa26cc49309fe136250ac0350d0d284e1d581a2892b06c4a824227844e1a1a04bc495012e0092491c7f104f2248a21bc5f9086d284602c910e941f0fb48534a0d85e20bf454c4a0988a21ba2503c78110dd280e2e292d48de7144ca1a46eb8de61bac0214495892a0092500c7c90add0d2e3dc87c5069527fe1ae86f4866f00a419b49eba0aa27ac82149fb87ee0ffca5449e78126279a4fcc2d30a361354a1a49f78066122a360c6c10d92010a4f9c4550f6215ba4f8c5190ad927b601482ba93d3193c3cc4495808a12524f3c099045927962e3808693c709e418089e28f0f14643c349e387da4c724f0c45128f5277e758943493bb16742288bba9397051c4e5478181261e024ecc7172aad275e02b955493ab115ca6249d184f20c0415940b1828e4d92036c0b100da0d9e0f581f715c101b605889c100da0a5c1b349cd88ae15ba4e5c13d004901b605889c101620d9c036935703d60b944e4cb7d102a2dea4e3c13d01fa068a4e0c1eb03fa2a324c3c451091520e602283d480db07ac0fe80b1151a07ac85580b116da0d9c91e81eb01622dbc05881eb168e02c41b382e526ae13bc1d4859d130e07ac5bd8b7d101e11042ff86e3126623948a28b6908a220e4049806d0a3604f4a1a406d804a01b49e94839861a4b32208c20116c90d9e10080b104e707ac5b240b1835e184c9f5883907da42ac139841104f242dc0ea80b1045a0264a5d81bd10de00ec2e482b305760f54182931126110c4615982b70cf64c4a139c9c1080e46b441c81fd04e6204c7db831106ce270e5668775902a2b2a139c1fd138209cc8d682e5159909ce0fe89c104e620e2188c775096109ce309840703aa053425891ad062217fc05583ed15962a6c27c880f0e060bd4371809104e60b4c04c907d00760aea4e0c9c1231d1dd62bd8774938320e44d48898937f16744d493e9028653143b491cd00ba1714012807d10dd22669f383c127d2050c05985e70e0a4f1a00fc3ed003d20e6880954111310a2e41c828a913346144d78143040207dc58c8af10bfe16741d589bf034a2c5403a807109f220542209023138224cc44c8b0e89e717fc22084f3227245124e0d3e70782050ca2f8572937f) (ReplayFast.packedGroup 6 0xa8257acb2d136a46b457c93c915e914e629c8b0895f315dc0cd4af5936a46b40cd910116762ce42fe8af69137440457045399662433459d44ed96f613b45b644118a7207ac208832915dd203e0868073034d14e61948539113644044e0853986522bbc57a92c503d62db4194894527922df45bd8a7f101e010429c4af586520d9c577d10100912b961408042958b01d40d241f3869200a40f94a9995323bb459e41f386364e140f9813686870164a8a41f3836607ca19dc34306752af655e8c368df717e437d8664957f2cec40c8b16957b2064632495d92ba2b3245dc7dd11752ae62309084954b1f4c1a6421d843a524a551cf770a8a41fa546d0690a8a3d9a540c3e32745226e02489c08bfb17f427c889b291d28de329864f0f6d28b651b8e0492af255c55b49ad96f6206c5b244b983f212e2279c9c916f62df42798b6e934f1b9c0d24995840209ca1c5c38b2a91205636587e68a7301240f58b46809b26545e54049934e14e40268201145a012454089ac8093204c0248815075243ea024c81300922fda516c9a70a7201341008a2d17ee2a061f2882126bd28b64d3806d0a720804026848317f22fc461d8a2d2156443461690ab221a2fb45f784ef0aee1894a7488eb29722f7a40acbf5102a2fe2516c1f715f50c9e3c28326934f14e4516804d1502269c451865101b6186c49b810712ca14344f79056950702340458b88950314e49e48a2d809a26b61008bf6934f07dc5804721980620546024539809a26b2111c61707ce239c2a494ea8283101c511404d828214e4111804c828314e40268aa3009a14e439083150282244420a888706a1236e3868a048e43508429cc201009a07dc29c8407276e0e6c49b810d28de01c44d346b5880e4edc1cd90cb258a04249d680210b861ad4a754539962e4b149d685eb00424ab40cd8c4502124fc42e185b307d6070461b85110aee4b1475e83a3181e1e7c1b187890e420f0429c81d48e430e8c1b187890a2215dc9628ebd275a0fac39085730a7304946bf8fad11b510e647590b3219a303a026c20103ee013489f439d8c2610e2026c3e3073a07f454181e10a72101c51183e30c2e53ac0ea94bd0166190483e804d256e522a29cc4070a7107860f083af8bf24a641d781c2935b07f4552499590322f724abc81b1595245601891ae91bb1e7c86688dd1afd088e9108415074626541a88655044624543c8895686c74c3ca7f8362932b10541be8915021a26b241bc8a317f91ad626d91e5134d136e9629191275910e627f82d3087247748e286ed0d6910e62fc861309260b4c25c843909b50cc6785832d06623e149ed9008897b0c641fc8837097925e64308e3891fb0034004815e91e338bc0bb8f1a911b02a43e0881090c32184516905490c311a42358e3a9097394472784631c8d209603081568f670ee43d94101864204049b34593872e164a3a7c24700850f6e361804283b312640ec42eb87b60baa1fbc3f71119164e0a494a489d3050ca5244a98d96086c13843fb90c20fea14ec4e9094904de07f810d004904be5638137053a212c097429d825e0a7425487090d1a440441593170b2a241c31e84cf023a2a0c5658a9b15822a9438180f71e5512a6384878b09522b322aec5010b2512a6254874f104a133c2ae863c909716549bd429d853a212a43fc2f50121216638182f511f920b62f993c0853b17cc9e0812f825e20b49cb8abf025e20b414e8ac11506212c0468ac5014e142c4838abd023a2a9427580f70a0a39a214ed339025f2afc4788acb053a04bc41589070d1a066c3008ac115062a940468ecd10aa42cc8808a9b07fe1c0c42c88031502562c561412f90960a7441583e7266a066c3008a8d15822aac561812f0a2217a499380ef105618242278575132a152a14ec87f0d1a20ac483811d0c1a101ca5e878b0e122b045668a83154a13c4254829d011a03dcaa984cf1cd121fe425855115992166278885911961292425ca8d03ba2a0a2c9c451232a25e209bc137156d12de2f993e2826f04dc563938115c904de55f8137156d0cae2c98484826f2b1c1958acb10fe440454d887f22021c4c57a8aef15622be45728703035e17cc854820b013213c40028ab90be6082c55e8aab000a42a404c808907da429c306819b158604dc4978931112e212c41e87490d662c2c05582d301be12dc23384d309a2412a585d29124ea049427a805f11622a941d0945c95f32bd45664aef8c1a10349368aef03a92bd691088ff15df257c572c1f515052a5640f80a886572b1c43f8acb157e2adc54a8a8103ea023c541832b159a2ac454f8ad5a2022a6a195c5f32442508c1f58ab705fa488447f8aa522022adc54a83db0ca20c5454d8d571ab239f41f9827525f21b9c8ce8f0b00720cac7c24a9f89e22a7a175c2eb271921fe55b81e915190bae43f82ea8def184c37b4acf91e6137a561caab0f3e2b0a562c82d009121f63069322848f102c1198395048e556a13fc3bb04fe50b22d8c08f0dca16c443e4aafa39218e42618556953f13342d8c5b126752a5e25f856494fb130c17046af8e461abc4b449f5a67a27d466e4a4594fa2abc07b8a9e8e270bd45068a968aa320943a7860b09521fc40d685f30e26113c91784c10aa10d3e52283c9069d2ae64f3859513f24a42558cacd155b2b2c40b8ab694db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x486c328831528ae2e643728ebe83ef310c38180ad0be630dc53b8c290af216b48a887611da507ae984943e83c3010461f40498082012440e934718dd0126020804880db01040424049987e24fc6224041840207dc024822103fa01b4020914108e22c5a020c041227e07f454e81e10336101c1f380490c2e1c6c0ea8ac1024a23745508aaa80830124020935703fe09ca036c22100da2c5c0fe914106660d9a036c1fd00da44fc54e8acb15aa07f454e81e1080e0f9c111819b03fa2a7402483270bfa1c6c62f406d8092010488690ab00da314c0cd8253097207fc0f5804916f62d1c9f285fc84a70124020806d033642ac8868c53188609cc9ff82530bfa2f2a162c3b703a9094e02482c5008108860f581fd04422cec56681ff16f908ee289853083bf09e4205869d04a60c1413c840b0d3a1bec11d81df04b60ad225cc049052e0102238d35700810ed627f8617035e494c22b84d909fe17e42498a31092a11542ef87530a3212e20f0d1ad03c10cce024848300810886238822113690a4e17b82fd167d08861008471044207fc89f422188e209ca0ffc04901da0102054c2fd05ee2e9a026c2fd05ee2a4a024c0a903fe28ac0ff81eb015201344098049135908362d7848483ff1a140f580a9009a2bbc3ba40a9815254d440981ff03d6241c4e441ff928a02a60f59535009a204c3908b4f009302a43928048809b08840268a2b03fe013411081fd138507fe026822110260ea40ff94e703d627220ffc04d044207dc2f2404d844254d402681fd12b90136a9a822103d61dd48809535044207ac3ba861b009a03b607680fd0e0a19a4009878081db26a41a883c107da06f407690a6809b0884a9a804d03d61dd4100861b0c46187431081ff07ba0bb413a864707f2156418c86530fde15dc55e88a3041a023c14985bb0b7a0ed4251429384ea0f7436f82930b7e149c19985248b7f234446b9321119616fa36fc87b11024c8446685bf8b7e128a334c617020e03f438282d313c915de1d581c10b4e042c452921b076e069c8f28577051d194e110953504023112323c2212a6a07aca7487748c370884a9a81f7157d18665738b928ab3303c40c8c22841b083461744efa7d222640a184ee859f5054a55422188e21a143f883291026186c3108623040207ac0fe81f7135a255c32386191ac202a420a94912442228c16787a51e7e1b7c53686510ca6079c38983410cd215643658221075654b2389cffb0ec63fca167c1af07da52f44d482cf107111c63bb871308e207f48a0477795f21c4e1b3881d13811a161d986848df70c148714685a842265200cc0190949199e1dc9478827723f409d46539732206c5d84647962e206c59c4625825226022ffca4514e6178e07880f5161d0ed646683b487f327ec5e683f91821173600d839f026e28822c8c9cb09d913e628d8a5e89971ca438944a78c8e458a1f8c3d907e1110647786fa83c30f9c0f0429b80520a6a123c653048d0ebe1f383ae864f28ec09740eb81d60c9a21cc1af13f110b64fb811e882300bc3bb40fb87520692039c4cb1f1901062c88041247a1732020c1eb087207ac020807316dd010602084a70b2210441d494ef0b5e20a436682a70d0a17341f389211c2e2532020c1eb00e616442e684a7103a16bc2f18b7b16fa13e417d85ff00822d1c21682750882268c49980ab11ca13ec07d93e50c4901062c880410b99129e2c893c903d601cc2e68591103a2da402084a68c8f07acac845cd80e60d9a2dbcfb320c248547b345a5934e069a216cb6d16fa17fc21644ed87525292216c49d16fa13b45bd842d168d1646100807304e515f60a490c4894316dc25043f187e24f72279c50f0a224c34307819a894f13cc5a3447b8b22435a09dc0e10241040609d8100887301cc5a042e3824206c4924407380e6440415082e280e70b8ca10898f087201cc4f782e3244202e4059820912c90cc61988fd080e7186c21c82e3131e44041a08315082a1864039810b0b4a4884a5e921b1fee02cc8f288510fa2191a039c43905c6263c8808315068211ec0cd85a7014e105430d8351094e3fc42be902300e63762253c41506a2488428684cf298e199a147c5a7051d0b8e2e68439139e486ca8e81c10772517c1df83b70bee0b8c0058031094d273e45185cd936a4f242e649b583ee26d22e6c4390c36263c2e6923d105e169432889cf0402310a4e7c201173213e484a86e5139d16960e083b70216143430b83510b4a01cc85b8537034e13243ea848a939f0804617498f914617360fb85cc929b01d4368826d21fa122a475cf7b2126150484145cd8872185c4da8407075224dca5e800b00e2191a2bbc5cd216d129e1d5864687ef0f641fb443995ea10e4253847111d5129e880804915ea10e445189af08e2066c2bb9421129a08045cc8c2f18860f7404784a6929b08045e544399662440457a861b08720f9c4c74439887223ae1008c3688732bd45858b31220210e40cd8af527d2050c2ce889909df0034083894d00d110e6a748201087213e42778c5b13a630ba21cc2010aee17fc2f1862511d610e48598407219a273c5e085fd18412c2e1008b0b04022cc457a819b0aee44040248c4517ba2ecc62e8407139e0f7404784a718e12cc64518af4961746b462243f786f20fda57acfa503ee2bd44da8af9a202) (ReplayFast.packedGroup 6 0x4d5c8558865061a02c4415878113ba14348d6822f01ba08e606a8e8a845f01045b48fdb09ee13ac62b420780822f645bb8c6d18de255462c41ff81fa04f40d041ab87da01143c082b281db037474e40bb8042066c2ce89a9017606ac30385f3040e18e40a380ed0f8a4d8a0d5c041017600840cd81ab0f5a1a54182858b135216743ac81ff0f8a1f24aac41ff808200840cd89cb138e069416a802500ae14844ef41ab8042066c05d89a901db1d6499789cb13aa009205dc0ed0175042e303884c817700840cd80bb0f6a1eb420b822f0b161e9c3d889a907da16740d686630216545c3c181ff0356563a0ffd517228607fa085c3ab135200840cd8961139602ec3da859d03460694035810a845f00840cd80bb0f5a0fb40d680cf0be6081c00a835d2352051c2ce860f0c72115c2c487c50baa563c27140cf80821a5205dc0410042066c4df80bb0b3a273485480ce817700840cd89a90b3a0fb44b089cb298a0a6450190a708ae02ea100c60f05aa3b14a7141ffa34227b441c41c1808231320d5c6cb0f8a1efcaa7829b0d0d04ce0208bd682170fb40d6810701fa02ec2ed88388177041c07e89988043008405d804907d6439a024c0bb279a012205dc02102664efc05d810b004244040f48b4e82172fdc05dc13300424efc09985ad0be64dac0999345026616b444783ab0266204c05d85ad004214f410081c12202042c0d581ff045e07a45ab422f83d20a4c1fb41ff8ca207f40ff90628217042c90d951d045d06ae0108133220206aa117d26903464ab40af42218c1a24ea100c133040e01ac09982070b5a069402f8059024a07042f9802104f2193440980bb127e0c0413782dd06861acc1f7870104021ff40a28601100224bc4988897107a54f46038c20840304cc88685ad10f207fe6148579186d070653b813283730c04a9940bb826602ec9a2414583d22df205dc3970042102c09993370b5a17cc29e88130372180405d810b028a44340e0921b0346069c13f83b9024a479453b828f276a143c7589151046635ec38084e506de0ba43cd87fb125e24c441d883d0a9a152c0ff8b6908c61d240f48b7a83ff2da42318749188507f66218b990dca30ba05dc133102629dc00280ba837304cc99b81ab927e2df40f48c44817700840998397035616b444785f322a2182429e80bb0ca20a040dc41aba4d23d1428e810701fa06aa0dcc1330be6008413f8397081616b429e81ad255a07f40d38107037244ec34e934883fb00c489d824719a902ee304840b0be606b41f68279040e1a741ea8015047202ec28f8a3905cd06ae01283b9270904ce0248a6300410126020802103c207a42dc402180424f340248bb700424d1c010893f0be64f340248133108a22f44dc8c05238e2e344098c030b6220da099c021279a01245a781e917ed00860208bd9008201240fe802102661ad46004133903a4f240208b77183e31bc63680ad026500860fe81f703fe00841008041219617842e188ef275a4b141d1810903c2307c6308c6f0d2a1e7c1b1878912f606ac20f8221189a16bc366850312e908862bc90170f7a407a0d5c0410a22433449688d312ca06ac6264201874600849d692c50212488420a828509b647943ca88db034d07fe0208049180107f6024839703fa0f9c99a8403045e0214084831b256e0d2c11f956e83fb53a40fbc041019f2ddc0f481e0810b01046004069876e508a024c04900d2021499b868d0be6211449f88bd13722f045e5881317ba0d041fb408580822f64034c04900d24cdc34685f3108a16b449f88bd1026460c27280cf1372228c17880850c020fdc6108b8f14e23062042cc711766308c62e808f06f20212067cc451886180426680cf114630ba067c1e701da2e62042c6e505d501a602488a3008201240fb808505e231bc0768baf0fde14f462c808f29d2307c1bc879f07ee204c1d580cf0cd232d403481250979033e020857708321a5436783ab18de2ebca748c1f06f21fbc06791e500fa4674382803912ca09b462690fd1315033e1bc83292516049425e8cc91af2033c0638a371ad23234153850300624b82042c041009207dc4518c5928420104a2a8c1f06f223fc09282f107e60f640428c6d102613c421188ab115a224c41e88b10f3620443808a6f01da2eba0fbc04103ee30fc637923d080e274c63093bd18da204c0768baf2a06228c62c41f78082207461f4145821649a42d38397028906ae2bc8524828b04040a281a2809301249c081aa8093010470e8048835701240d581e9168d06ae02483d905e202440d581e916f6205c2d683f716ae0e5c85e8207168216c40fb41ab809202440d5893f16f907de4478b6c835707a4024409180823872024c041012207dc024933917b10126024809103ee4ce402083e716ee02b40d59357175e20a470b8c1f0b6a0fea0fbc1f703fa1dc4048882b03fb01040fb90ab009218046368b7717b22ebc04280ad0e0609d4409887e83ef02449a38041012201243008c5918da2ddc5ec80850e060bd42788401015a204c85a90e5183e25dcab84091809218040fb90ab03fa07842848b990ee2204c5e5827505da2d9405680910e02124c30489b683fb42ac434804106822d845e38b9500da30f40568275134907de0fb8041270230fa0fbc04903c22d945e58c2f188602b417a81f7221a)) (q (ReplayFast.packedGroup 6 0xaa44ff46938b8e1af2346ca03269d1a1e60180f51655180e1f386028d0b144c28d811e8cff05744158c428cd33ecc83282cb1da5194e70d8fdd08ca3f6201ec2a50079192e409932c8c8f52f422046458b5a1faa321c4c312b11906415890683e70c6c0f9937081d703ac2ef4429885201b230dc5a70c2f0774142418f860e07f407bc6430c82186c1868313060e2d1c462814115ee185c203878b17a2194405384f10dca3a6c0f78a9b235a066c07b8ea110fa2f4c2bc8501179d03de319818f0b464e947358bd301ee2eda321c30703ba078c57b93471535190618683071709188e27e861c8c4339ac74381811d41187e32794368c3b17c49c4461b86260c1c5ed461795ee022c5c2422b8456337c48b417f82fe28b40c481811bd105fe6fe8f5d02fe3bda2fec79d01162c9a258cbb318e21b9462e442d94fe2db2211caeb154e2c8a1d7c12902562d521b5c82100d90bb617a82ed0845052e78581771c4105064458407029612c45278141044700cc018907c8283088c1d381408447052c3469575075e12c42038a4f235a010421483130b7a19442168037044611442cc86d10915088e28681bd00ce07020decde101ae394a0a7c3130861052e0cd802102965634751888b029e0f9c1118617129617f40de414f8296066c010840707ce258c4739297132607520a5c407258e066c010814b029e483c0cd80210296053c4cd80410d1a0dac83e878123ca0e4455085bd0ca210b6478818302f237da1b5c40707ce0e44217882912ee0dac373814f033600840a5899b008210b403281831bb510b6346819b0296053c4cd867f0dce0f9c1b58407085e19442de842b0042010421680d705a600cc6f0442da05e394c0c38033211a09248d187c307090dae0a7867f033600840a5899b00821a344bb8aa10b7a194428680b305a61324267845b0c82009c019803b00da0e44368826d085a0dac3e790770c36187472e8e2f1c26396c34989708c3b060c80d461b9cbe060c81e45fd880e53ac00881d48453180411443db8d960f6a2bfc5bd0ca23fca10fc21f0afd162e1ad855884b7162c4f8825a8bcb0ee4a5645bf8ff21a4c2df87a10c96191448087068b7f1a4c48c88e3120623ec321870680030d643bd870b0f460004919412f8d1a0c72020c041025d16f602095708b73010487c45b580822a222d8c041152116ae0208b808b4f010459a457780822c1a2adc041182d15660208c1e8a9f0104619453180822daa292c04116a514860208b4c89e7010455944db8082309a26cc041187913460208bf2897b010456444b980822b1a253c0411575120e0208ba088e301045ca442380822eb2209c0411625102e0208b3687f7010458e43f380822c821cfc04115fd0d9e0208af286c701045e3435d80822cca1a5c04118810d1e0208b78856b2c5c0468c2e843720bc2d587e6807300e4aab830113b2086c34f8a5725660d1a10dc0392aae0c044ec8343056a0abc10d83b904660d2c1ca826e869708cc205825906de1a941a3c2810e9d0ad618089c4855b2b8c0fa8b66807300e40efc40b07da09e40d6869d0602555c1198395142e156a01cc23300720ab418088b500fa0e54133407d80fa5512051c1f115c100e645a807d060209e41a381df056a00e405141df8dc61bbc03781de868f0c04aab88b5046609e403e878f2aa64604aa282ff043248e433d826a868709e4ab390d886672d94193c041187e078c0ee8ab7162e0c762f990cb02150c168358fdd05d71d0439f873720c2418c959906485cf1fcc3fa80428537207c14d829d88264bfa14dc61f27a10a5e12182de852b0edc965429380822f1c0fa8af2851f010458381f5181503fe02b8458812f016c00f80938082222202dc3e5061a120c1d291032a0e219414b83c10786016c10b932512720d1c856809301fe4d5c3e694f92696025c52441fd80822f620aec04118d9016e9ab829722061024432950709060c3400f815d094e0bd4147870303fa016c14a829310ba3b0214ac041003e120c14b815d22061024147886510260e94186826f2a661acc5b484f710b22dda149c3a50d52444c02f9365033e169c712405b80b646846ec84cf1c46034c73f405b874a016c02c87d926c907f6020801f09060a5c0ae9357094e440c204828f10ca0bd440983ef074a0c3403a8b6909ee07f496686e3269a18145bb428f80822de40ee8b3683fb4d5c00f8483094e01ac14b815d061a468402082f529ca3ae20aec0411689024e86991a10f9a016a00fc0dd00420e7c00f810903360c749d689a901261e044e5806b033d0516268854e821700840cd859d00d2223c0a240698042066c4318021033616740a286070be618e4409934f01ba01a4085809114ee00145b4865109ca30bc5fb8c371732310c0fe85e9011e0bec8318e91094a4ab446488cf118e0eac46a88831216406c14a874b065a0cbc2318f290a52412425f84f2828b02440f040698042066c9f4806927cd0246010819b0b3a037404886070be624fc31c8813104e223c53b84ef16d207a4149815d16da05145a78b4116f629fc04785b1053a2d1c467883f07560fc446c8b56812300840cd859d09de02420f6c6dd03d90a160208b7684ff0104637427380822eba129c97910c241842369052847f01fc526422f8bd253ea06ec0210336167405d83a9138e) (ReplayFast.packedGroup 6 0x20240a9814107c60f9432894410a0a194408e804103a2561c02186cb142a27d20e8d58710561de40a8867d0f7e07420a9c61303aa054c04b801d1012157427a8009295649a41b04153801206bc00e823d077e184c0ea926d098606fc2ae8367012e2024020815302a212b44fa87c911ee00ec0fc811c82a706bc00e823d077e184c0ea926d098606fc0a987cd13e9054e9f580092202052c88981af003a08f41df861303aa49b426181bf0a0a0eec1dc88090c62177cac3856302a6010c37089f50ca20aa415787db04cd054e1ae8814829706bc00e823d077e184c0ea926d098606fc282855d22020d9c00480971012087449585df04b6158c4158a4901ea1b0c35881530fcd03d6020837907d6257c1a0831501ea48940a58e21030a3fea0a5cc4f18921b945cf40f5a4d21e340a580db067603d4625433b9bd60614784421d835e007411e83bf0c26075493684c3037e24ac1b3801d0aba202432781af047a0efc30981d524da130c0df800900160eec04b804104b655dc332864106760cf410e837886cf08f41df801d035e0d3c93684c323a108f600e823d24d903c660180f10d0d08f600e93051012025c059823d06ce55cc1b04367803a2024059823d012e0d9a1bccc2906e307d458f4367905620241b0c041045b07ec116435d8fb627d21a7c5ef233d0d2e50d8c34866b0bd417e8bc4852752ac967428f841a399212dc01d0c2606bc557423d8be6257ca1640018d36000210ec8f7043a1f340e841f9808207e4912864911be405c20f822d83de2c5a0fcc34d0f7607460e8817902f6405a0e8cf25030e3c4c2318f18838b46549f141bf8c5a155a0a9c01d0c2606bc127824d090e27d4261862d0aa505464598638828b1a2c34786911f75050e27584f718b502e679181671ec9007611e8141012e007405c408187da55e200ec01d047a184c0d784930bf213fc0a288130102177c0a1851904b65182040c23d0bf2124c00e80810c26175c3f9911b012a026c1168a690739050e00e870f09fe08f42fc84930c2606bc0a185de828b007427f823d0bf2124c5138613035e00141da85df0e1e050e28c81f91451007611e8141012e184c0d780cf0fe210540f0801d0286051424985f9092a155c1b8954b0136454a0a1c143047a0504067895b047a050406787ad087605443b480810c2615a42e281530ea606fa0a9c23d0282078404b814583f601020a1c23d0282033c00e8719226e078409987f10f5a020408986130a7a116c2288599086e1c444b395872432171438686c10cde050c1f686510b7a0c5480084491fd9050e0a98415035e18540e289e7255d020604b81130102050c1db823d0c2605140a081d30172239c2a44145876e55ec0a0822d11ce02e20a1c23d0282184c1498033028605142288a27130e561c03686c9105e1c3444641458382050c149803303a2094c0a289f483a3050c0e8828f00da08f40a08a6725e90a3e036823d0282184cac38997019d07460a182930066074436789f483a30a4c0198143028a1b3c12941458c26132485b4143852600dc019823d0282025c2cc81430fe217240e080cf028a15c422a828f291a07420a2c6bf0d8a0b9a0a1c613216e08f40a08097028616641498033047a050430981af028a07542ab84d30986281406786cf090e0702149c09702260204abd86f6851f115426482e722a61b1402080670cba327a040c23d0b1e184c08a810505a617dc04086ba84b71bb41c081f8847b025c8d94227a642300a106c08d011e2bb2089c11305ca044c20a80970c2607840fd84350c8e01020ddc7ef04fd044e0898097028246ca089c0970c2606bc21a857b041a044c2b982d302a208b485b8441093227941e38041037607ec2ef8557069e15849388eb109b2140ca55875713ea136a106c097086a4fc40a1c5f9017346240204097875616744d79465028646b430993eb27d213bc0d281a30166195401985e7265e1e6c41a8097111e18f403e8827102602e40fa867f056a30bc2788e8a81732bdc58b8b0905e22c041bc83d906320fc445583611675025e9f483ab028616740d281a3006602cc2f384f90caa13bc309883501de4f9c1f780ab27d626bca3291ad0172104c1b3839f081615dc1fd82f106f208341138275012e2bb2113c7ef06f20c641ec889f114222444558703066a0fc41ae878910261842106cd451ade35a413184691ae502e62ce84ef27d646b4147859d09de51948d6829303ea4fa405983ab028616740d18655017208249f383ef135e46b41a584d10a9e16e43f7831909b2089c1068470844f0f7c0d482750116227c42a8ecc841b16740a18a13028616744f993e901724f9c11e83c3076e184c12d820d032e1b1c18782ff0cc61e9c997420da7d24f9c1e0859d028627cc27482270992083436287c90faa1e1c331420d841a167412981c0844f4f9c1e393e90c2616740a189f304b65314a1a95870f921efc2e28663044e10e2106c6cd08a2140c10646fba19a1c0c49445b9869e1ca42dc806c869f1ca406742b387d20adc1a782b2863f0fa418f879106911bbe36f845f1ca91b7e35486bd08d2117472546bd88da11ac55c46b5903e0df2354c84b1c9e11bc23290808d4b1714969428b8ef60a2a34fc81716751a7643a90268d2b0edca3644878d2a121c4f5469593d638ec23090468553))) (q (q (ReplayFast.packedGroup 6 0xeac1788a37054e1b4436187b70cc247dc37a813f252207540d2878d05290bc61d588450be216b41cf91ab266e18343f487e50da21b0c36587990cc247dc37a813f252207540d180b324160a5209fc13f0272507488984e30f560b4a176d3b90267440417882ed00b604ca178c2e926aa07f417881e083fb44040fe41338266057417a836285db057417682fb0b550a7640f829c87bb07d456f435f88a21b442424319a3c60dca025c04b06be247a13ac31907ba09d20d5c7ed035640942a290388357150434e411980660384029818b03560462295c5a10bde144c29944ff832a50544bf44bd897a078c1a3432b8a02114419544f98d4e507227bc3e51c2d13be501935089d7544c2808a5089d307a4193448f83ba123a208c1f50821136e20881e915ad136658781e915b1134e303856b14b2171431c44d1a09a416c22e9066873f171c1cf44a79cf639b42a08e76891f07d45ae448d9fba118c7ec4489951a4112243c1e908eb077458b404988ea012223bc477009111ce239804888e313ac024446f89ee0122235c46b009111b62c0804888d315e4024446788ce0122232c4650091118e231804888c31184024445f88be012222ec45d0091111e2238048888b1114024445b88de0122226c46d0091112e2348048838b1e740e2444982820a121d9c5970d190e260a58a4486d70ecc1b541f3871207ca220c1612851032602380c8887b1d34959443b802a17321fccbc307f1091e33082468617158c185433186520cc221cc2e70cd910de173865e886b058c0bc8f5a885b17cc934803321450d9e0ca91c285cb194c02441098e3e0074172836702120b940858a8683b342ac02041098e3e0b94084836727e217e40f081e903f601040ec82848227085c328410985ca1c7c0848113150d042638f82e502120d9a20ac5870091104e58a81dd16c510465ad81dd1619102e0fa81e915c104d609a85410a7e3d4a204c5a10c5a189c97643fb9e9a04d42a18fee87e7286458a43d99c92060c812439b828220b4301815882a3181c0a843819056165438a406780ce01221a8c8c5008107de2168b7a815b0d449d6810927e20e040fb839b07b20fcc511818f057e515c056875d0eda498a056c3510ca216f49d6838103ee0e6c1f98a23031e0afca2b8285015a3b5a1f9c35103ee0f644098381081210141f982078b7a081a1f9d3c903ed0f661cd8433062601b20fbc1f706a10e06010811303350d46049861b0736101c1c085af101e0d421ebc0b30bb90e060498381028701240e880a70ca216f428681431d350f067e480cd1d8d0ed60268ab4838b07145d2422b95060f620d0c1a711ee01020b2c165078208aa0bfc0e501d205a60d083b482cb05fc0b2816902e637b20e0c1c10091094e129848f00910f060b3817502e237d21a7c49f20290cf602483c123ae2102166c5d50a36021c01242c780ae12fc1a784588543204c036414b82c2052a050d0b703aa256405086e71171028675189630141089e4b19156838340547138461202506de246833d009103de3bd841081eb12242438048819727d4024406380b609ca024c0490196018c58f80f503de129a065c0f510560fc403180ca81eb07048d3850516d246b40e083f326a6066c03183a92abe0f942d686d50be203d438480ab0f16049499b8c150bc20f5c48382e9163e06a488082a1126e31449ce807101ee0ffc3cf8601034e03bc0db8855216622144498803059a1c0c163822687e720ac0e043718c3e26f43db4063809205045b4404998522da402480970382012420c80630be6192c0fd81c106e22da2024cb69038210641f988130092018c0fd8371887a0102024c419033601241b843f383822da430683f314f20dc21f9c1c103f60fc63b8804087df095caa343df8b4214da1ecc20d15f90f066f78f2308da3c9a1dac16f00810e7e2e78638873b2d7c0ed8b1081eb03d457443799d4a3d647af844b1eb502ee9e680ba85df02b4142427584ea0bbc98041f9842e0c7a0ebc5f324d2429ca55805103ad02460ae837909724f240fc81e10122024a0fcd3c903f10e062e0861a83a308340e8848286f346241bc8285028246c21bcc15d06f255fc1c0437986f20e060b081c7150d0de6414815c862f0c5c49c8936843f126c10f834886cf10d44d7844c86bb0aa4020433d8d521b7c35e86ef1c910cee0b581771df50c9608e852b26310aa608e88f684b71e1c1928156847b17c42498cc6843b07ec25c41f9812607de0fb81d9804217ac0cd41d1811e022c1f941c5850e17f207ac287041a022c58d40c98d2e491a005c01d019252d40e2800b01ea101c1db809710124a2c1b08f4513ce50b2064c01d0b2a03220e7c1631e3d0326064801d01ea073c20383b7012e2024a1a85c5214e0d82064c01d01ea15740e781c5080e0edc01980371e8a07442b794350b8a4d0c4098379019227d20e8c595003907160e2801d0c26138c24c89b2838b03d400e81cf05a6146c2ca943481eb03d452780f50c26076427141bf9cf639940b48e6c82a7083430c808b1619052e2ff85e315f503d600e81c5001244040d7801d047a0efc30981d524da130c0df85050aba0d9c04b88090296054c0e8895f0ca203d20e8c01d0aba0de20a9c0410282032a0a5c14b035e007411e83bf0c26075493684c3037e14141b383bb012e) (ReplayFast.packedGroup 6 0x28040db407f87ce050403f804100ce034c05884db284617143ad91db14224552058c0d3047e02c403f804100ce140c036845100ca109425e8141142205ba212c23f0082019c281806d14b210420b7c04107ce05040d681a1214e05bc21285c914b6527226dc4db0081034e11f807f008205040c78429057e1044983847a80ff02c4307823f00ca0f9c0a081ad247a018c02d80ad03fe4f24036850d0b7a19447f082ef0852109c85281a5020e272c24c807f038619ac2e285c90106276c8e9407f8b4a01fc66b8a47261902c611f8065028213cc29d806300b616f432894710cee15fc0c782ef01a60afc0588ee723423a6a29dc065008251c403344f380ca4f2402089e100cd10a6189842885a343c404a83e711ce01942c8423f80ca4c9c2f984f306a24d14010934f0c660e4c1688425031a00842f9934f268a18ac3198813264e03f49e680dd251e0f9c0d6888f132250b4002823e85a313cc1a88065004217cc9a793450c660e4c168862b10264a3c993803701ba44ec9e683e7035a06944e5807f1322001430c84c5148e109c17244f380ce1bfc280806689b7019425ec18510f111ee0c280c703063b2a208c18511c10e4e010838f24110bd617a84bd03c6181438188950b610bbe177818e828f43c495288e7012a03848d18025028e0082027c51b009d0bc62cd8ac4853328240494101985e205c62e40bb943e0bc462140938126165c0a480810202144c8f793172aca47442f78589102612fc0028565036600941048a5508f502060498597072651242be80710292223c04b860f02c20d4c374853b0f6a4cbc9be85ab265a17ec4f98a1d0486094414c83b310561f9c2638081024244c4194849b07861b84328828701763e0c7ef818110d622741bf8fc8827f104426d40bb827e0cca040c0bb06820202215c4f31fb9024e049861308060e4c21583b9283d184e2c985fb849214ea2fcc45b20e5160e235845d1c6915762098e9e869317e482f4257872220ac1f187970636201c33782570691156e26784c9001515560c18dfe800f00b40034531812e01021dad0290082060c0bc816d1c9a3cc427a8f748423547c91341bf8a62042c2ad41818cea08420bac5f32a2602060408fdd037e01041328fc9030205d478384f51e95020604081bf8be6182431c882b063902062f98609035a01047ee841508da066c13d848d00ae489403b94ab010200d4a9d8f83077e13cc28284c50ca206fc1da8ba889e73f6c2258fde81bb4f3406e423182da38b210ed4ab0461042e085806d043a20bca74821d0fee46242bb421d8282169c0f794e90af5042e2c180938126042c10e918909e50876085821c883b3f6420e905089d713aca4b855c870b478c1c244b38a5a15521a3c821068d12ae22481e309710fee1fd87dd0f8a04d21fdcfcb09563d2209ac13507f512ae2a085451f9e1f0c7ea414d8c26415a050ce2702ee3c4204dc5f30c1a026c3a984ab0bf603840a684b301411a36713901308ce4062345c78f2aa6055a343c1ef03f62c32110c07104410b7e131825105bd19fe7378ea102ea3a1a33ed06320da118c824467788de11c462d466f8b421faa336c42303ba07da332d017030a11940208d6320260694331c4c528390f061e08fc90f1a0354741465f8e5e41ea32ec3b72661192632490668ca7391423290508c933904232904c89772d0c0ee8af085f70bec25d404b8d36012a323d0531c6e119482142919fc239d47f182910e5a2ec230cc8130c6226c230acf8304c6383a309d04908c238f21cecb5f024e30220f2c39d03ca07c456d4611a02a389c22690188bff1f7c55245fd902e2df22fcd05108c239122bec5970af917de832904b08ca38fa2f5c7db04a5178e831845b20d9178671e906308ca41222eec46b20c5173e33b90568b9b532c71b434fa0360d3c741442388462bb43728b248b8f05dc71e45c3a0d6417c2358e448b830edc89445ab8b8617142ca925e8b1f3d9c0b6901682f705e40bd81631eb900ae3da802a870b25bc8f983848b0f453c3f145838626160a2c0c01b001a26122bdc351097115e62f888ec8aef2b3425c881f07e1132e2658a0d1569158626b91f319890276180809c848f01048558a7a813b0e5445a824704661d7c04e89730d861baa246c48d1fbd0ed61488fe085f70edc90b404d876a013417d8a8e8a87019c2ab40d18ac203444758aa30a8614fc7b945618ac215dc2a185451dc115de6808ea68ae30cb479a45619dc63bc42a08eac8aaf105471c455388ca3a222a7c057121d15267698ecf08c63b52299c037111e460226cce8f08273a342318e8885a34ee4031c2d10826057417d806285a30b4420940918e520242209c1e105fa0242067c109019d0086010819a87bb104c0f483dc8217007c085848fa58a02b219bc031006a179218fc48f09b10c6692d8318826741a42319070825f04bc9bf813285db0cdc090412f82660bb417491010682025c0cd812f11fe04e499b891124420b4c1d587aa825f440450f812f063e0bd433f431fa2020bb45e542f185ea2f2a09fc2fd03ea0fca097c53d22020bb41a08133025e0ba499b860d0b5a0eac1788845073e085c1f4831f087617c429987e90da21b0c45783110dae1e3c09f9113110e15ca299d52729290d8e58a82f515e10bc642285f10b5a0e7c8d593370c1a)) (q (ReplayFast.packedGroup 6 0x576008823513c60374128807709d60042085c10b016200442ca8607013208d411980dd07da19342f987810a3654642b64147896e0042085c011053a038e00880dd013242ac020864d0466461c0a3819a81b34db4008409982de038c06c815d00fe00441f685f3038602640bf80dd0c0e036431c815d01c605bc47b81df0c9a443c8d18a250f82042a0dac0110be606b454b417fa156004432681df01ba05640cd80e301b20574020817f00220374020864d03be461c0d4c19b03f62a2a0bfc4111c0a06e42364143898e25a2071c01101b217cc8a880110a0203640ae80e2823f0d0c4b440e380220c041f685f32156070c9a180e30fb605fc0318781098e25f2071c0110be606b49a186090fb6186425f806281b300440ae80dd07da17cc0d681430c4e070c85380990b42047c07280e301b21f7c180826b0052177c2608a7c81b30c04085826701b20ac4140414380220c0406e85a10b52050c4a881990fb21f74519419fa39200420ccc99f0021057600880d10b5205720b7c01101ba07620aec01113c6034406e83ed0be601dc8538011002a278c06e85a1023d034600880dd07da06b430480d106ee278c180830902de567c03b82e1002a015c391890f068606641b2814302ba047c3be88a90a2a130430c419984ba10f4a70416f916e0042068c01101ba278c068816f00a601dc280835e82df004406889e301ba2524342814281a300444f180dd0be603444eb915082bb262457240d1802219340ef80dd02b2066c13c8301114e278c1f685f302ba0964132830913a2538404f804102ea05bc91c8a37019e525cacf40cf8022034428080ce82df004417095132b3d057600889e301ba077c180815d116e567a0aec0110336193406e8159035618241f685f3035a1cec170890f146e1c743918717008205d491c843729c2130412e862506f1051e0fd81e316a2032c5b3837b1695050e00883ed26d9042e180826e820f131493a40fd8ade066c067c46d0911032e5b285fd16f501fe03f841101f901fe0c3807e816342a400840ad815a116406540ad92d60042048c7c50c710216105801080ff1044acb406d8ace018e24580ca80b7080c33c828b25cd00763d4955a8023024400e84b9010a01b4056801100b6109c0ee92c70509016e056805b0216185a02dc107015a004404283a900da016c3ec8063033e09c401d80b080c701b42ce819b0f9e16bc00880850752018c03f81990ab20d6c12191e31f063c341fd405b820e02141d4941100fe0ca41b5806d015a033c24981b50022016c03182a1034a068c03a8071000a050c128858a82871f9c535848d23c625b4a408a0305c5041e042806d015a00441d487c3034a068c01980b1926e185a056c011010a0ea402d836b0b4e02c4010859d09da271c056806b133502b604285a7144610140a082a1040d004604283a900b6018c03f836b015a19442de80cf0b4e02c40088e210446062c19840cf810a016c2de865100c606ec03f82a102ba06a40da814303a2029c73e818f04fe2a7c03a81dd0ce21c0c0df8275090502b603f8329010a02b42d3836b019e07f430b40cf8b4e021402d8107050a46b4067819a820f07742d340cf835201fc0ae81c702de09fc4a78272815b0f9c91e8146810b033c083407f815a169c04280cf003a078403f84b8815b033c00e806d035206d404281e10972186c02d827307c202b406781e1003a12e402d90af031e46b40cd827307c60a840ae8601062e10fa067c01d00da106441780cf0fee15dc01081f50b4d05be142810b0ab100760f785a702de034c0f181ef0b4e05bc0a0806d003a066c1508525068e05049bc837b16de23bc290416f83f6041e2dc815c803b00748d240d3871a025604a80b106a2078c069809501620d440b79327251e00440a081b70c06041a0dec0df0c6608c2083c19b02b2041c4c0882b1c19041e1868037020d06de18980950162034c0b7830d06a2066c236928f0aa200441f3814110264cd41cd83a716ae06dc3b89582836f26046fe8e05037a06dc0e583711c121ce45bd41cba9922df20dec7c70496382c1ac8dfa836f2604703416f905a0252083d5832b3e153c03b40fd8462381206fc16d1c55034e04a85a9116e0252058d347012b0c4c0a0842900da0574213830d05de12ac0108299016211bc04a40b1891e008491e801107ce06b42cd807505e207fc8528147020e19442de89cb1942379c0418a4707aa1e0c8e94095861a12ac247923d02820bbc0c782bf062600441f38095028e19442de850d1dce394ca2b818b20f902562558021061a0c4c05880d321e22b74952809501fa009403584ec81a719442de850d1ef102c618984ab00420a640a0830d05de112421482e90022072c05880df011243c42ac86510b7a14340de902f04920d5c7df40b1831e0c4c0ae82a1109242cc9b0881d04fd02b6410827e802308fc0a08285002200840f1857a802308fc008859d0b3202c203fd2c500b602b2008c23f0022078c224401180fe02ac008823f00ca05041c980410b6a0e34855831301a6063a03fc011047e01940a0807f072601042da90ab071a0c4c0c782ef01a701b4150815d10420bd203fc011047e0e34214847a802308fc03f82d100221bc4058c0670971004603f82d121e202541f388e7254a08fc00884b900ca019c208845109f6) (q (ReplayFast.packedGroup 6 0x3b401d82b105da044c4e540ed846e077c3e083b3027a035c0c5848304ea0cc48e6828d0b9211ec25c80ed261a04840ef820b02fe19ec37a8661087a1944273902d06023762076c23703be1f041d98149027a035c0c58483066247341ad84b902c20ca4086817f01da51c4241827503be1f042b48061041619ec37a8661087a1f6c3288287149211bc27382d50b9a3e34889833881db077c10583dc81af08dc0ef80ed0f9a086c11b81df01da1ee434080d70a660eaca41833102fe12e40b0835b04165334328923907ba0a1c194832b09ce11bc03e8f8d0566399c1248339841e21ac44e901520ba3ec41ac837e843703b4340823703be035c29983ab0346520ca24833102fe172c01a833913960d6c10584b7299a194452484390562044e28e841681db035c1d58237066205fc0ef834d0416044a06bc2370a660eaca41833102fe0a340ef84b90a7a0d6c1058b750436094433d843d04ba1f0437a866109ce098c03e80d701da3f9206bc4d11d1a035c82944d1863e148c7818f2d1e220004780421b851a0cc40bf823703be082c5ba835b0756520c0d184b904360c7c3f391f30a4a134429184859e423c8c22f8f26843708dc25b81df04160d6c1d581a3066205fc14684850ace086c048863e8a6708dc0d385eb03bd14ae7f18fe10e5a3fa2292d053208a117c83041bd8de6144c0c584fa802306f4008404f809e004212bc2570021148630e80108137026c00843c1878200420bac1750021145630c801084430884008450d8c8a0042285c5ab002114264c1801086570cac00845058a560042281d3450021134e269801089df13bc00845018a6600421efc3df002113f62c0801089f74a8c00844f3a4560042276c57900210fc61f8801089d723e400844e1905a00421cdc39b00210e061c08010885b10b400842c7858e0042204c40900211376879801089b74a74008439f873e00420a8c151002112f68cb80108973195c0084325864a004211ec23d0021075e0eb8010896f49ac00843b387660042257c843002112b643e80108957190400844a9a70e004200bc0170021123e54a801089171ad400844838d4a004223dc693002111463258010889f4d44008431d863a0042224c767002110fe4a38010886f113c0084431924a0042214c6730021109e2708010884b263400844219062004220cc78d002110464af8010881f243c00844058c6a00421fec85300210fee26e801087c723b400843e18d7200421eac6ad00210f4e29a8010875b202c008439394ea00421c6c77100210dee3a8801086f312b40084377884200421b8d51300210dae993801086bf3cf4008435ba34e00421a8ceab00210d1e6d4801086874f340084331a69e004218bd3bb00210c26996801085eb4c5c00842f1a6360042177d38b00210b469a1801085734d0400842a1a4de004214ed25700210a6e93480108533472c008428da3a20042145d15100210a16285801084ff44640084279a1ea004213ac607002109ce313801084e3163400842678b460042127c5a1002108fe2cf8010846f165c00842358b2a0042118c6090021088e2f780108417209c00842078c1a0042101c509002107fe280801083fb13f400841f3903e00420f0c82b0021077e31e801083b318ec00841d18c7200420e5c6370021071e3198010838718c400841bf8c5e00420ddc62d002106e63158010836f17cc008417f8be200420b7c5ad00210576556857682b7223c008414fa0e2390c226905c82970ffc1fe8b4303e62d42081c011092613f430491190c465054874861f1d6d026600885d70b9217441e985db01c60262075c1ef0845038e008814f01d6038c2d685a1023a051c002863300520f441e39573020614240208a41081e052c656820d0d0d053e00880e30b5a051c31983c7029e55cc00281038fe2040a0a7c01101d6038c2d685a1023a051c31983c70a12053c020806718fa052e0fd814a828f16a400841178a0a0042075c01101c618cc1e393a1002216b42d480050fe203ac081c22d156103ae00886330b92472a071c0110c660f1c07193cd0b52001407593a1273200449e685c9214e040c2ca81470b52045a0a3c0110ba20f1c49281d5297a056a08bc0050fe2042e0f180ca81d700443f8835101d5038e00885a1002216a400885c9078e429c319934512a255f407180950861038e00880050fe2038c075c041159a142455640e380ce325206ec011000a204c08b40ad897e486204cc6392a261862048c67b0d021f9a03fc07f0612004203fc0112152026411b82330122042c0a380ad0f6e198451b83ed013e038c03f8243075902b600883ed0be606b43f8860b01d6248a03fc01101ba027c02082350c9a08cc0ac82370be601fc12787c50159038e0088099046a0244085830113c603742d487cb00ee12a4071414780220264119809102160fb4058809f028e2624071c29b01c5051e00886d90ce628dc37a40918022042c04c8237046a0c044f183ed04f216543d3815d012205bc0a390d905721bac92641478022278c04c8235021616540ae809102de08cc06e83ed0c9a17cc0a3817f29c20904a8c801101ba027c0dac07f008105fe00885950db206d42c286cb00c5024611b8301095e292c14680110052181c2f9809104e105be008860701ba0fb42f981ad0bbe125434287812a75) (ReplayFast.packedGroup 6 0x18c264803d031a074c13582a5055e0ac414f833f00de090408f839503d509ae3ed82530372292403184c9102600140f081c30ca200f40c681d3059a478c165886f055609aa166c4bf038606e40f08813000a115c24a8a0705970eac53d418d831a198c2208040807b1b8c0b4941d0cc606bc0d981ad00de29ec4e5944b00790b0e2328e431c1e389c34c805a857b10d479142ad829210f425e410da0661bf436c93d481ef043401a803300e23e340209053082a417407b8f228523424c8488fbd0d36016a13dc275044609ea0a4c1490a4906c63238583036238e2141c22305150a0616380eb0a6207da121c4e903ed087e0fd83328413032c40b832683bb4cd420190b0837b07d459541b18c8e1184822419784be098c0434181852e3cda043c087203104867f28fdd0a463c1a044c1330242118c7928fb301123e3a090cf911e4e3ed4044c32d1935021e221819680cb025c021c23702b6006200dc2ad03d2077458c40198036045c00d8065008605441d5807500d601c413a82370362007c0de8451000a04842638455097e132424a80250366021c26285650bbe02240d187e70a1e03bc3c482090dc6139418f813f0bd2006429441218036010c0de8451046e06c400f828700ea01941d5807102c2404c823821f0346013c7b181210652085c7c5818110ce21ac85f889d242a0e0c7d7841b0492123210fc043208e0eac8098075046e001400d8151012601c40b0818b038a3c84827821f16ca106c0fa848d15a609241ac8fae843f07a40ee92d116063e2c1ac82431f5d06f600d80430362007c0a883ab0212070c0de901320a2107c14041bd898e13241ee8487019641cc83d8edf019a1cac0618fe920f2512c74b4065846e01940de41c584ea272c2b181b3057906c60a8831d0ca208dc03a81510756024c05381b10366126428e83150682123426384c908aa43f414193af29f20f241dd83d1146a070c2b287e7043e29aa0d8c275046e029c03a806b00e2272c01281b10a36013c26384bf0a2a0f740e28e8f1d261cc474b41c5841a04fa0a8c3ab021209d411b843f2792078415c830d031e113c3f4824902fe054426484c70ace19440e2866d1f8e3bcc165909a838b029c328829105862a640e28703058e3bd40e48f7e858f077421142c39cc23a4c165872b1ce50a460538c5b041a398474982cb1ce1082601281210506126a0a8c075046e4f248d6830d0ca219b433e40b5846e056a032c07500d608dc13a82f50a2613ec409818b041200148f681b30d560b1a025c7bb0f9a0542021c26305721b3c128826504ba006c03a823700ca058402187bb0f9a13bc0a8844f0316131c264814302fe0f0402586151d723c1c7d18fe7065a011c48d404b8836033476c8edf14c21cdc5e4404384c6006c021904d1fca13240668eda80870ddc00d826305721b3c08482650096010c281844f02fe025c21e80b509920a4476f80cd1fd10a46164828188ea032a05ac275046e113c2e28097073e140c13182b904a20994038856b20263ebc7ec84e3209610744e580b5058612ea021c6cb0d8609d413186e300de006c03a823700d61f0405685150a32010c36d807103860b9c40980650d66139423988c1121a22fc46382b90d9e025c0ad8651003e0a04252808921a60b3417184c91e420bfc822428189ca316c283833280971b2c36182e704a2099412e801b00ea01ac03882370a7a0a040e187c10646407c8098fab1ac61dec02586631ead0a0613182b90d9e099412e86cb003608dc0328503089e1f940bf858505020cac14194a72a8a0d047f482910c290cae26384cf1fb20334767432385ce09d429e81c30f8202b424a80250366145428c80430506131c7c58faf0002413a00dc35b046e025c23d80d709b612e400d813e85ff148c18f42ed864615c215dc1e10fd10ace33b908f18b50a761318fdc82930a742258148853b415422e9046852f3c9c2318f2084730cbc5ef4197a02e118c809408388c641ca00dc07501ae12e4238801b04c6097424e80831d160adc10640839fb601f40668ed0803701d423884b9046e006c041809704723a2c0cb820c847301d400d8237093a11c404b84b90106029c0cbced100ea11c40cb830d0972086e2058332832f03347ed408389ae052482a401b80ea024c035807101ae12e413a801b00ea11c4049806b093a035c25c82372a8a3a2c82a820d011a023c82c9057012e0a7424e9545017e450c1808197052a0a5a00dc471093a006c24c84df01060b5403e8e8b20aa0834046808f20b2415c395819704aa0bfc3b98fdb07ca0fca0cbc72b1f1a0aec15b83e504be0c3c58a834f06aa30820a4c52508c6410a089c51309f5043682d906f0896419a076d0151c4e11ac80b40d7897208dc0ef809704160d6c1ee80d7046e0cc4076825303be062c0bf820b0ca2043411b848304ea15ac517830108de41547ed8735019a416426b8ed0821b035c11b833101da094c0ef818b07661ee40868097090609d42b580570a16065c0bf820b149212dc23d816122261d0c5178ccd0cee3e3482d8e8b202a3ec47758f64821b025c19880d7046e03b4129818b02fe077c1058651056209541ad84b907ba08dc2418a2f085611bc11c40ed866205fc11b81df0416194425b835b01ae172c1468483097219ec3e086f50766473436d813d0292))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca43cf8b04815707dc0ed8422812705e46f940919eca02267b1845f1ed102064eb94ab001a10b203cc0e9004d0006105800080df06548ab404f86820c542464039810e404a013c4c9098a483a003c0610992041a000c001004e06e40e3806f0102001c0d7928b0986145494580b3075601c40d180e50bcd003e328825d04c60c42003c027038e02ac0379311149207cc003800f03361edc00cc489003214fc2a08f6e8033114c7b1400f83c21944040801f0002009c0e380ab00de04fc1ee81f30036001c0b081c3037219dc3718813000a15bc52c943526b600643cd87c10f72068c2ea831f010e00cc2f482e307d201e434194510072003c1fa8401029500e602783dd003619dc52486510dc600e416a89df0e0204dc3a34039865215bc33b86e3236a466c4ef841921a60ba401c4079865250d42ec856f0f3619dc32886e3000a1bd491c86db0f5e10641008cfb21a60fe4174800f00731d2c3a3814508c61c0c7d9914b1ecd003e484890b2166231c25087fe800f020403783970002001c3e0825106e5001e04080930336194400f81f303c2006c30087ef07ba29240008027037202ac04881c700de0e5c0d180ef06a605840e1867726221b8c409806b007246d406784c3001e02fca8b851500f2143c28f852d0fce1e6c0038255091a0224076400780360f7408f8931107a19dc003808901da1d2c209846320264134ad08f8a800f0f7408f892f107618042ae854b0a8e001c3819064800f0f740768b47091a04b41248fb3000e3e3a08fc601291e45ac9c18b42819f04fc3d78eb109c61bd49fb8491063e11a428885e90a4e362496d40918832551445a8499236a138a040c06f0156009c0e181c7037200049888a490ca207840f980410102033c04883950072039c3d786f50cf629ec43794ab002a0d92067c1e10ade296402787c114f60d94437409183e6194452493110002009c055806f008202040e181c703c2066c3db8a7b10de106415580cf026902060e381b903aa4a2c1db83c3081a0144acf855b14a61edc912819b04be11b40d5817b104501be0558001149207cc029806f032201dc1ca800d12c652c488091b5001501be000805309ea02ac01381c7037219dc988865103c207cc37188130102066c0378041295601dc23680b1001a258c0ca92852a1a06bc26185150a3e14dc3e6855d01220ba406b80f70452043e8ac81fb162903de0f781fb15e1035e0fd8c3081230354246406f810200040558027038e06e49888a4903e601bc09c85b30f6e024437a87af00e20b4a037c081000213d401381c703724c4437180d70cf61f3413185370dea01bc36c82f90a29035e0f98001004e071c04084f503864c44524865101ae1edc4dd87e7087624d45ba40d783c2194400f83dd03e6066c33b86e3102600e404480d7168607d456840d783d212ea044c01b0c021332040c0010156009c0e181c70372078440980d709ea1414040813d00ca194400f948302c2014c524800500e2071404886f50f5e106416a911301ee098c12a8089032d03de282865105b62dd41ee831f024203b4179833281db0bf425d40d7800213d428280530156009c0e38a490ca207840f994ab00ee02c401a80d705b603b45ba82510fce46dca4a910114f503b60008053295601dc01a865103e6078452480ab0162035c2f2800d14660c443e0843d076e002c1b794b081af0c048da800b14f502ae01381c30372000452486510dc6204c00284430992015c07f84bf00ca1254503803d23e6198c0d783cb078a01bca58825f04920dba01ec1b903c2074c53d4027800219dc5248651007a02ac02b80ff01ae010491280270ace1f1480a90d102da3dda013c0010156015c52480ff01ae01dc91280410ca219dc01e802701ee1f4480a90d102f23cca013c677000202ac02b8a4901fe035c03b80351f1a009c91280410ca200f433d87db0f9a094437a86d321a20a4481540ab8ca219dc00082ad007b05bc12787dd0fb2010401e9227202a016e02081791e4500f600a8053057a53dc1b2842c800319dc5248001038e05bc3ee87d9008203d4308948d030605b470140018cee194401e800104a619ec3e087cd087a1bd436981a103620a0c076847b04a608c41458acf036e035c501811b2186010408e80270432290c7c6824b030e0a42000c1c3037200f40d08677149219440f081f30dc6204c002811f024a038402d810f003e006c1ee813f000202ac26480630d6619ec3e087cd0dea192436981b3031a0ba43a5890910be07345a38a9f011a2b820c6c813038606840708059099219240d9902d003e14048a184c30372001417290d305c60ddc0cd818d1c6a38e429f8e428367132418082d505ca009c10c81b31c6a0b0c71c41b3800a0636332813788360cca007c06f06024ff2000c6510342043c52486e3031a47cc030941d0cc614f42c981b300de324c0078137054a19941808b751bbe092c6968d9f1b36000468c418d80c61ebca2d410f949219440208a7b0882104433187af05b2018a02dc03d034207cc3288a49262206e40e1811f01c2204c00281af2202198c8da8063001619ec3e087cd03361bd432486d30db21ebc28a82d30a3e009c10c810f008211b480b83d903061114708805b1cad047e0d281b4807b4c44524865103c207cc3718813000a1f6c12981b90386) (ReplayFast.packedGroup 6 0x28600e816f0082051c0e380bd0172028406580a51eae040e0208179036102960a3816f008e01042208117019e071c11a824f2afa08440198013002a2544028928b085a02940fc8365044a102424b84c1023e042a065cf690aaa3d642338dfc817302f40b78041022e007405c85551ead02e63e9804702de01042208147049e09741318f5702f206c4abe8211006602e4009801512a210b469c80a4817b045c02382350336071c00e816f0082051c0b1816d02d6032c3e38103026e15141da80bd1e2504de0e38047208202f478e41039c52151471840cb82de01040b68163022e071c00e8047028e0284788868d017b08d40cd81292afa02f4028928b07c2032a05ec235033604ac094957d00a24a2c5ab40a1808200d6810816d1ee100760508035003a033c0dd816f0082011c0a38235049e110408b81030fa602e40a68137081202f408e81f901d502f6070816f0082011c0a38235049e05744a8920f02ae281c05e8341062a019c70d415d82de011c11a824f03f253fc1f58243218e10c44a541378f8e1f4c11a816f049e1754261849724ea254453283da8207011c0b78041088200740dd8235049e040c261849924ea002402f951f12a2431ca2e80a48173033c11a867b26221bd436c8408814300d400e816f008202840bc80b8814300d400e816f0142010200ec147046a05bc970800d032a4a140d7801d0986040e06781bb04e6071c0a38235049e0a2c071401d846a05bc0a392e1032a06bc0069285032610340dd8273049e094400e84c3026d00d60b78041028e08d40ae805325c2064c27a94ab006a0654206829b030606743e987c704c61b3c08182510cee0dbc7c68199066e0bb41158e68833b05e4242419982de05e40204183828e05bc023824f036a3c443ec82630d9e040c0ee82d7071105760a380f50fb20d240e0816f0082011c116841f064e10945b241038f8e1f4c2ff8387048a1702069c6cf0ced02561769030811315dc40b8aca80b7057409480ca808f0224023805b012a051c069826a81130224150831303c2011c02d809502de08d42bd8147049e1f1c47991d71226040c0cc951e82070dac3c981030ced034e02d958d02de08d42bd819b0c4a051c11a808923c60a84189804700b602540b7857b049e100c069838506e60db479c811d079a0c843c993a9047a19da044c04700b6563404a816f046a15ec0a3824f01ea1f1c0bd819b011205f431280d3033905f67b28dff08c23d8a044c1c10f2602240c1817d1bfd02260b8808883073bec2308de8820709fc1a881db282a0c0c36b40898a8a059c6f840478542051c0b7805b012a078411a857b049e0c4c13180470112076492d80ff0fc6196c4f44089836e0872023c09503c2066411a819b0652016cac6814702de0c1c073809504aa3abc131830d04920c4c0c1857b049e0b3c10883990112244c07f8e6702061a244fe86770b9e085431288671eb63dec7a38ea9217e011c8bd408980b602540b7857b028e02240da418383c2016c0c141dd88de03c20ecc11d090a06d4078816708de3d920c1c4330492090202dc09503c205bc11a8147049e0e6c0c182ad023a07741038407086607649e2842f02fe19dc1dc8193276a098c02d81b483bb0654970418382de0e6c04a81e1028e08d412793c5055a04740d9817f03b2081c0ac933507ca13fc13f409582de02541cd824f055a047411a814703c207742bd818302f205dc71342ad83c208d40b784ab155205620eec4330492077204ac1e1086602540b7857b2b1a0a960f1829f83de2b8210ec36b07ce254410e42418f664cd20eec1bb04e64b840c9819503ba0c2c12041839e2202e60c18dee80f3033c93f80788113121405c816701110a466498d9108b6362a0d9c0410cee024e0d980928517470418587e2816702cc59742838e6216fa135cdff1ed211347b242678636478c9da94c0848306bc95384c301c508a6075814c836b06d480a41cd84ba0d320dad01908be404a049c0931c5506ce0bb81831e2905360d9814d036606d40d985e102de06cc2f08e3d039a08660fe8040839b060c0e642038082080c0ae41b98af6057203cc1bb00c206e40e2816100f108063ec819e836706cc0edc1fd0a4106ce0d984c903b638f20f5c16f034a1f243ed84ee83b7031c76b41b39c7a415c2ee81b320da11f47b5816f008205c40e6c7df203506ce0d98e3c838b08c425f80e28367113435985e320ae071c0d983f10d6605bc2f141b9837609cc8ef84bf03fa038c020826722dd06ce0dd8d971b2a05840d985c7000e3ca20dad06d1c7a119c82441b39ed605ac71e41b1808205b477c41ab881e560a0d0c16d0bea4b720cbc1a102c206ac80f816d02f2065a0d5c25f1fce033476e959f0062035474a4133826642220d0d071209e119c72141859c86061483441979ede13d4796418d878a0ef4217844082f741747218461209d05160f081de827b05e47924139828a04e409e414b8a56052c83c873720e9052e39f865e828b051409c9000828b04e484e8737213504f609e90a10e6a402a09ec7410e62401a09cc139027a1cac39e900c827b04e484f872f200904e6396873f0e72400a09bd16f01c5047e1449404820f09d4111851301c503b672285f920d503a6828907308ce3912071c5150bbe0744067c3bf01c502fe329906a8167)) (q (ReplayFast.packedGroup 6 0x1b603682b903c2113c131817f00520e0427088650ca20a040a640d383c20fba036c06d235a05441ad406d875208dc0d2806d0575033e08b803a819719440758620817b100c93c40b9868e0102059c1e108660c3424e80a7041a3772058c1d7006613d4acf928a811702c4106808b164902c61068ba281330efc04c40a3836e446a050c27104f5026e0808c5a812b08fc1b84029822e00a2049c20d1d29024602e9050810711a48224029802600a203cc1130de613d4031405d810641aa024c49f1bb900ee00981de8053082c0ef4025802612da00ec15b002700a400987dd0fbe051c0b7803b004a00741d383f1008e015ca55829b0459011e0488163090900ee0a380130f9600a43ef814f01ea1f7411a816f049e011c13580490076058c118819f071a06dc0cd812900f229ec45d81d300ba135c19e811b1c8a38fc6ee87f901ad01e6ac6829e8093004c3ef8029028e011c13587dd02de05ac1f840478052004c3ee816f008e0e341d3842506c1011e009823502de495201dc16f008205fc01480130fba067a014c013007605bc0a3802900f2132494581fd0082093c0dd82a5035a283c05881c501ca1e041d089508077004c014816f028e01e4264928b03fa010408b824f046a00ec328814d03c607da004c117097e07f400680091d921164071864f0cb23d3c1e786f8807706ec12f80ff13ae196c0068cab0a3e0712014c1bb0026051c0b78029004a0e9c01d8a7b141e0a6c0fe95828077004c0a3816f00520e9c01281d703fa0d82014c047009206ec13980130fba1f5c3e587df028e08d40b7824f01d2024c0cd8a0f0536036401483b9032e025401d81952276038c8b7825b00b2103ca8e4095876e09cc009823502de0b14a5e839501361422049c0130fbe1f740a380e902de00a402380130f961f7c0a3823502de093c0cb809314f622ec1ca819b012a028405180f303f62c643cf8b02814737bc2338f2681433c840bb8e34812b07bc059409380261f2c3ef8147032e011c06781bb04e608d40b783910336024c01dc03b06763d8c0b18df08127056495384070c850126009823502de06bc0d68a7b0af60e440ac8c7a808f004c3ef87dd028e05bc074823503361f2c12783a1072a0e9c4a882032242065c01d8f6302d638d201dc5451ed2119c6ff40258026051c0b7824f07420092014c57b040500760098147046a0e540c94013802607f4009801d0fb20e32012c951244d00760098147046a05bc127801d01ea478c014826b00760092014d27f23be45bc1368029047900960a38235003a03d48f1801302fe093c136826f00522504012823104fe124c0ed84fd282a4c2c4d04025835a051c11a801d01ea478c136802902de15dc009827f03b608f46528025029e0dcc5614025846a093c3de87652751007600e805700260144207401d82de051ca55801302fe454a009c14702de010400e80250092004c0dd80a10076015c913816d0082058c788403b82da1842009c03b004a012400e816f0082011c0a38235049e024c051844100260252051c041033604ac094805706320204264928b151607c456940958126009400e816f012a0102049c0930f86067a049c0930402028c0a3802502de0104024861102e219dc06f40a3828e08d400e91e3004a0dcc01d804902de0104023824f014606a2052c3af1836049c5b840a381fe196c11881af03a61354406959e8127082c14c403b828e033c06e4025803a051c0b7807900760374012403b812600740a3948d0c9e477c12791f308fa06fc3f18799046a478c10b803b04d9024e0df81b7028e05bc00e807908fa08d427c948d008240cc3b782290077051c11a801d09f205bc03c847d037e523432791df049e47cc3f1879924c611fc13b8267081a039a012c147003a08c412791df22de05bc93f84d50bbe1264012814702de08d494392e0804b051c0b7801d00f211f4a46864f046a13e403091e3008209bc1368025012619dc105876f061e0432012c0e100760092050c147046a00748eb848102de093c0db81bb2a3e1b3c0d94013803a051c11a91d7002612043e9816f0082093c48e84bf038a547c4a884090f0a0fac9ae942c812b071c48e818d019e06ec13981c7028e08d412784bf038a102407293a90b0d01260a38235003a478c0b780411eae3d0c0248f690aaa496c02b83191ede49f41ac8f6d012a3d9439985bf1ee2082c6104095aafa040a024c23502de01042408554803b011c0a3801d014202943e387d9009205f47b88f57083e098c7b28f4b1ede1d14367825106e63d0c1ac8c0c809305bc0208047046a02e4024809503ca04a40514095809202943e3801d02de010412780cb017a0254297811c819708d40cd4095814a051c0b7804101421f1c04a81c102f605c42a280d31c8d0256052816f008204ac02487d30142051c127825d0d9e084433b81cd1f1a02545f34049814a1f64050842502de010411a819b025200745b687c7046a066c3ec8425049e04a45b7812b028e17a40248b56817b02f42a2901302ce3c8205ed01f02ce3cb2024c5110d6615d41b98667017a149c46b88c304a207040bd81710a8a012205ec0ef01b102e611a819b02de007405c8047008204ac10383b1181d02e60b78041008e02e40948b648173011c11a8c38814b02840b7801d028e06d4020816d0121) (q (ReplayFast.packedGroup 6 0x15400c821880c301540348061008207f4023406180aa099401a404780aa00641f8805503be3dc40b1816d204209940238057244e3cba023c019008e00e420284a9036e024a02ac0130b860154076405d80da15ea02ac05520d5016e1d5821880ab3dc405f8e45099205cc76f81fd0082140c02a91d70f1e030474b40559ee239140b981fd03d60102016c02d0072099413182a0805b00e412e826300de066c0168055008229ec09a804d09960fb404f89d080ab00b401c80410f820d1a016c06f00720944132819b08da00b41f083731ece1f0402d906a805b066c236803904c605647b3819b08da00b47ee402780c2009a028c063099238e40638ed2807f1a8c3314039802600be001819a805b04a40958b5105fa0292010c2fd0169000e016800301a6045c01780210af6013402084cb013a091a010c0030042034a017c02d00c6000c0698117005e00860108063019a03542a484d903fa01f2017c57b009a089c2659211048d00b6016806302c2037c23680391e4a058c7b3805300ee003449380df072a00e2016c063000601a49128051019a1522001c0d301b2004c03180db0336097c01c802f00d248940288255000611b406b400380c601a4912805509ea097c01c8f670b6e21c4436806304be00e48308069244a01442a48055022e00b42098fb31f1e00fc00181c9026100fe0318069244a01444748287035500b60318069244a01442a48055007e01ec439884710e221b47d98f8f040a19d4016883322b604b414380af057e013a017c01300ba4184009805d00c6036401782551f2100be009805d030200bc19680d301b2036c071819b08d2411c2a08f6900c6045c1248fb51cb20d4c113802100e2083c143804f044226ec18f851709f501c600980e300ba06040cd8469065a21ac427889d01f207d41c1405d81c6004c03180d900ba0a5c231807104aa3e2a038c19b08d2453419692d110d6213c0fa80f880bb004c82280131e4a038c069819b00c6036408b825504923e3c0708fb3229a0d4c1ac835710ce04cc7b390bf251a0afc113807101ca01740748669100a51fa074c01300c6089c1eb85d281cb107c96840e38026018c06c825f01be00e2070c68f088e3e3c7d989ab2489036e009806301b201b42bd825f0072036c06fc1870279036e00980d900c601b412f80390af613d40c3858e81b3004c24640d7881e0102069c013029103260bf830881872a2c1ce40b581e22b2a04dc0130289024ea8f922480eb00ec409811700d601d404d8755027d01d603680410026204c11881ef04f20742015c80708060e2c125802a80d7004c4098065846210da01dc8130075012e03a80650096004c272842a80cb01d403281fd1fb501967ed804b0026123426384c900ca004c025848d23c60dd400c81911d7201ac7e4408780522922035cfdf1f463f8c7f380c906b242fc14188f51fd2282c0008fe080cb012c009806508861232025c069002601b41d5806b033602d403294830886044c0ba831f00960482035c0131fba01d429e8481075601a403684691fb214fc7f387c10f763fa41e982c9186d01a60c58018803f08c417840198026056c00c806d04360d0c0344019803a4a2c10381d5076e00640db801f28450066945807d00ea0064014806d040e370c0ea8001012e066c035831504aa1a52035c0190002004c1d581a3251601441038dc303aa53a40368029052a0d0403590fd191e04d2035c02900da0d04009853d00d61f04240813480d70eac009806d005209a41a2804f06ea1f9a00cc019242200ec0ff803b03fa01aa041c06d00520822035c03b0126006404190ff0462066c00982f100d603fc1ba86af04be1fa2035c50300da00a41ee801b00d6082402e4083805208c403680930336140c00982f107ba0c7c234906b05d60a7200cc01305a2024c038807500da066c28185c5044600641ba808700d653a447f8573146e3b0c1d582a70d42098c12e80d280d7020c18f401983be024c03580192256055200cc0930032066a043c093033600641d5806d0126066c03a844502fe088c2818029010e53a418f83dd08d2405c83582eb083e3f7412480c2810f00a403a817f0446024c036819b0a06466c04386a104c6097406988ff063e0f74234830481a705fc036819b0a0600a43db91f7262252d40a5807d07ba316c15b812f041a129a043c503034601b40cd84450a1a1df4043805d083e030c47f928b0caa28dc3cc40c3863e11a47b381a11f65024e11b8065089e110c4ce406d80260d6c0ff809302b601b2049c2b904c6024a036c06d0042030c045830d0571030e06184c900da008415c80d309b1030e049806d00420ae406983a501860dd415d40c38a92030c26c40d3861a029a049c09301a607fc12940d381260ea415d81a523e6018a049c0d701a6244c036802903c20d6c15c802109d602fc186815b014e19440a684b1058e07dc95384cf0bee1cb43fc809318b5034e15c806d0042034c20194e9071e069c0d280e103c21eec18b8aa909ee0d7c25a911f060e40b40ad806d004200a4328866d0cd5034e036835b004200a40f083a90d961eec1af81a7034a038427580d3017e21940c78e2502be4a9c20384ed099e0df432885f7029a1cb406d84230962316c5d88c630fde0ffc42d8c2081af035c23c835a81af1a8c036941d01f5) (ReplayFast.packedGroup 6 0x2e003800b046200a40238041033611b40338677009223bc009800505e2108400088f71c5a00440fd8115020a381410f894305a6009c90786bb081a21e402f951d05463864708826d0f8206143e6835904721922005c047008206b4146807b097e1304005808a800f011c0488449003a010400380b10115001e0488449003a004c0238041000a000447b821f0462072c2248049008e06b4880855b0d76074c00389e70105024600e8091008e01040f18b6f028207ec61b4091810a066c023801302b601042348067011602c471c408b800a087a044d221091e133c012408380520d0418a82e481031b0c01140278992009a03dc107051901e611181ec80ef004c4074073802643aa037c029011101b61d081f880c301b461b405d80522ec202dc0130ef9016600981a680af01b461740538efe12ca028c01307c5013e0f98d32809b004c177401980260062024c09901b9011e036831c8057004c3f2402380261fa200ac0572955001600284eb0001001611881e105e213ac118805d0026078421b806d0046024c08e951f095608c40f0800500da443c00a8013086e0d1c03a80670165008e00981e10046017447b82630865008e00982bb00ba008c01e802b254e156c04d403d86ea00e2015c2310026078402e84370549008e009825300c6132495380670aae078c5b7400583c2004c03680b90462004c0f080050f6a1f9415d958b0d9e28fc0118223095e18a428983d5015a0d1c26386511209008e01181e1000a1ed400982bb04c6094405e4023846201b400981e1086e001401582a8800b0784009834703c2008c0678004804708c400981e1086e562c053400583c2562c1188023000a017400981e1086e194404580ab0cfd008e118805d0806004c0f0843700da06bc953809b007a12b4255839f085e00a404c835d064a0f9448a808b01950016026801303c20d1c14281ff07fa0eb401184f307261724023804924720012023c06d104a0a1420183e103c2004c240958b009e519c3be895323520982011c01303c201b402c81572a2e0c0c026830715021b44119952d28cd0016118801303c210dc036868b008e017451e807500460d3c0c48004809b01b4037804c809f0c1c11982fa809b004c02e804711ed012620180130d960aec1b4806304a607fc9da4047846201b40ca801303c210dc1b382572185006600c81a4806700a462d402f83fe077a004c06d005243fc18a83410a06029c73a40059c6e012471e40018026011c00081490002011c0098117001200141d5825f074e0e84126803308da10540cd80a1091a013c0174033808e000400480050756096412f83a70742093401981170082004c01c848d04ea561c35884cb009a1bac35b4033822e004c0198051159600e42468079009a0344049829705fa0e22028c0130066013e236819b0142105408b8013091a013c17e8c36809f11b40cd80a1082a30d405480d1012603c414b4033822e133c20780410072123420a8079005f0cd41a54021962e1a7c59c40098002011c0098063005e000402380130756097c1d383a1072a0084019959f23b60022019c3ab04be004c0238001007212342a4803300ee014c26940338062031426c4021822e0dec05880b7244a3c9401c848d00f200841c4402f8002011c0098033000a0eac073855b005d00f600981e109d900ce00280330002011c009825f049a12342a482c11f6500ce02d83a7007a00cc4098001008e0c2401c403d8002011c009803d0386024201ec013008e000400283a104be096408b8039009e134c07b8119141d0026269802e800b0004023801300c50006009800123c6001426483ab074e066c01e81fd008208c4263846d0012204c33481d1006706dc07b400d85e21e62004c00103360eac023800503fa01042368395002601444eb800d0012249c01940098756015c912800513ae097c00082310fa2070c1ef8008807b00040cd83ab000a478c023801303fa050c020825f08da0142013c1af004e4a2a002c013008e094c000804700260eac02b80ff295649f412f827f07f6066c0208a4908da008c1594001802609d41d58005007a018412f825900ae120ca5584dd244a028c00981df008252ac03b820b000219dc149807303de2bb2030c005008e004c129403d800a004c23d4005800a00f48f980330abe1efc1d581fd008212fc22b8117074e042413a801306ee01c41099225014608b201ec00504ea004c21b803d008e004c00287e108aa0e841d583a700c207f402081170212004c076811300e3150c02a40618026047414882230dba18a201ec047002600143f083ab03fa131c22b83a1074e097c12c8213049a050c91280a1022e02045ba82b702720d0462d80b5051d001626384c908ae07f41d083ab074e004c40987c50fa2070c000800500e2018412f80811e9e21dc01e406180c20532038c0130475018613a84bf092a07f402084c70992115c08b844110ee05a4945811d140e090a00dc06d00520f74041801a808f0eac023405598ca318c40b8c36808f09943ed8013008e066c1a3804108da019c71c404784ea0e9c3ed8013008e07440db822c808f1f6c0648040806b03fc016403380e20056030804700aa3dc40b08035002a058c7974015806648944eb80150072028492c406180aa3dc4030807104ca05b40e74071808e)))) (q (q (ReplayFast.packedGroup 5 0x4c1a38005076e0f141e3806100d6021c042876b001e00c41558251011206dc023801d002a567c7584089948201f402582e100f501ae409800100460974131865c80c700040118013068e4f7c213806184ba0edc1e1843d286500f64098013068e01ac0318061021210a43d28375007a1b2c144848b0e1a125c09183b7004a537c007406380d6204c0098347000a022403186cb013210a43d282890e1a125c01294df056a025204cc06b00c102566ee85531d19022603580888127030c702403b8006204c009803b00ca102a044c03323e6000400cc005003229ea030c01b000a29ea01dc00301120082019c1ff00750086002881300260de40fa8020802300cc030801081230bf417b805c80e304241f08158801b08c40064029805201c201ac02900690236014947e80ab00a402a408b8052042a016c0290059003e014800e810b00a49884083805206e203dc029017501de014867680e700a491c4069805212c2030c02903cd0086014802080bf08c4666404d80521c9a024c0290de9009e0148650804b08c4271401d8462177a008c029172d002e0148314800f1b945cc4003800a00a40038003036e0f74008800b005206dc0bf810f008100460148223036e06f461a400b812e066c00581ff12ca01a4039400b8052004c0bf867708d2002c0e190528017004c83540078006088c0db8007001607d40098b3b011200940f98109063e07fc0cd846920d5002e0038c4501120cca003c003036e001c0fa81e915c2000c0bf800703f6010417e81f5012e066c30094e9012e1fdc0018223036e14e45848b2d125e1e7c1fb851110762c041d18019024a152c2a68469088607fc03b83d72249001e001817f000e002c020400783de001a005c33322021fdc001822302fe30bc097809729d20184278819b0c021444003808d1796303ca47879f125a24bc42b883b1d9a2fdc1d18019004e04940ff80770a9a0f5c5424007836e2c5a001c00500060ccc0018005000e2c5c01491010022000c005801d010a19dc000804d000a07bc0208019012e53a40cd8c43004f0494622808d0bda18045e58c0f291e1e7c37d892d125e231c41d84a30b761534231854a802300a4001801d000a001c1999101025e0d8c0f78040800700a400e800703ea07a40fd804100060bf40978ade800708c4042801d03d207d400981cb009a001c49e889b03d207d457081f515ee00a40fa8b39005207ec0208097033653a40fa867700261c0c58483f70df62c043598111165a000c23484c720c9002e003801d000a30bc0fa8b24800f08c40038095001607f4210400b808e010400580b1000a078c02081fb16c9) (ReplayFast.packedGroup 4 0x204c00c8013068e0de400d801d056a01542348e8d0046014494591f32969008e4098013068e00140008419230200a401b80590105007600d8813002600140cd801900aa11a483290690ff2311200dc81300260d1c002819b003201dc000837900361acc03a82b500aa11a482984cf1da600740158789045e22fc0638476803b133c88091e9081a023200dc019000200e4011805b0d5647cc26b92950f6d0066084848f1ac21e9438685610d9600e2007c033000500360018813002600bc0018813000200ec01e800d001e011c00d804700461b0c365802b02120f8421387190e1a18a403680190276016200ac0470035003e0008813007a008c36586c305ce00340158013068e001402081df0882003c25f84c7084e00a41118079007e00740298164801f004c4098347008200f400280fd00e2022a006c813007a00040118263007a204c0318005002a003400983470002008c361825d04a222bc15b8031001e00943c79553148201f4022804b05ba01ea012c3ed00fe2974026400f868e0194520954500fa1264012844300861202006c813007a000401580230d96004c1a38087010a0124039876b04fa0b7c00783e90019003e4098013068e094413186cb009209f40398005001e294c044805f008e10644eb8024802b204c000802b0046)) (q (ReplayFast.packedGroup 3 0x14003819b1026004c1a38001008e029c0a98c3708d23a32000c81300260d1c0028007033601042368001014e054c74640018082019c002819b08da204c00983790002003c1f08071012500060008013006a00b43558080800f204c0098347000a001c008806502a5003e00280130051001e409800f000a04240098347000e0104ac180288023204c0078005186e004c1a38007008210547464007800a204c0098347008e054c0538057004e3a440038010801f07fc00b400d8006204c0098347000a00ec00681af06f2003c00c801b012e007461b8041082a0ad40148a411d19007603c83768037204c00f80050336) (q (ReplayFast.packedGroup 2 0x340018813000a011c0008007041a002401080148013004c1a38008800f204c009834700e90016003800100de204c0098347000a009c03a8055006600a420a958320c63a34034808f102e0172003c00100de204c009800508520244005802f0212066c027801308da019c00c80351c3d00064098013005e) (ReplayFast.packedGroup 0 0x18813003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31837 : (runProg 6 (evenMask 217) (s31837,get4 s31837 0) p31837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h62 h72 h80 h84 h98 h103 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3235,Z7673,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4494,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6770,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7770,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5968,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6981,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3818,Z489,Z489⟩,⟨(R u84 Z1228 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2061 103),Z6262,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2787,(R (R Z7205 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨Z581,Z4156,Z581,Z581⟩,⟨(R (R Z1438 u20 20) u60 60),Z5426,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2251,(R (R Z6534 u34 34) u98 98),Z2251,Z2251⟩,⟨(R u113 Z2933 113),Z7501,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3297 124),(R (R Z7696 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4539,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u16 Z1626 16),(R (R Z5703 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2454 16),Z6824,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R Z294 u72 72),Z3591,Z7845,(R Z294 u72 72)⟩,⟨Z1132,Z4981,Z1132,Z1132⟩,⟨(R Z1945 u34 34),Z6012,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2603 113),Z7017,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨(R u93 Z1292 93),Z5160,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨Z2831,(R (R Z7248 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R Z613 u80 80),Z4212,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5476,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2280 124),(R (R Z6564 u34 34) u98 98),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3021 u60 60),Z7567,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,Z7732,(R u1 Z90 1)⟩,⟨(R u84 Z1017 84),Z4596,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6845 u34 34) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3654,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1154,(R (R Z5040 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2006 103),Z6108,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z2662 124),Z7114,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z544,Z4068,Z544,Z544⟩,⟨Z1350,(R (R Z5220 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2198,Z6440,Z2198,Z2198⟩,⟨Z2858,Z7320,Z2858,Z2858⟩⟩,⟨⟨(R Z720 u80 80),Z4332,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6618,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3083 124),Z7611,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,(R (R Z7748 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u84 Z1033 84),Z4691,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1825,(R (R Z5845 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2515 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1197,(R (R Z5071 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2028 103),Z6180,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2731,Z7138,Z2731,Z2731⟩⟩,⟨⟨Z565,(R (R Z4115 u62 62) u126 126),Z565,Z565⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨Z2230,Z6490,Z2230,Z2230⟩,⟨Z2878,Z7351,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4415 u62 62) u126 126),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1508 29),Z5588,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6726,Z2329,Z2329⟩,⟨(R u124 Z3099 124),(R (R Z7647 u34 34) u98 98),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,Z7679,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4507 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5657,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6774,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z247,Z3539,Z7780,Z247⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨(R Z1867 u98 98),Z5982,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2575,(R (R Z6992 u34 34) u98 98),Z2575,Z2575⟩⟩,⟨⟨Z497,Z3826,Z497,Z497⟩,⟨(R u84 Z1234 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2070,Z6276,Z2070,Z2070⟩,⟨(R Z2810 u39 39),Z7231,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z585,Z4170,Z585,Z585⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨Z2260,(R (R Z6541 u34 34) u98 98),Z2260,Z2260⟩,⟨Z2946,Z7515,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3308 124),Z7704,(R u1 Z37 1)⟩,⟨Z934,(R (R Z4548 u62 62) u126 126),Z934,Z934⟩,⟨Z1650,(R (R Z5715 u62 62) u126 126),Z1650,Z1650⟩,⟨Z2467,Z6830,Z2467,Z2467⟩⟩,⟨⟨(R Z299 u72 72),Z3613,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1136,Z4998,Z1136,Z1136⟩,⟨(R Z1950 u34 34),Z6024,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2614 113),Z7060,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,⟨Z1307,Z5172,Z1307,Z1307⟩,⟨(R Z2161 u34 34),Z6404,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2840,(R (R Z7252 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4228,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1458 124),(R (R Z5492 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2285 124),Z6570,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3029 124),Z7577,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,(R (R Z7736 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),(R (R Z4616 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),(R (R Z5759 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2496 49),Z6849,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3674,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1166,Z5050,Z1166,Z1166⟩,⟨(R u103 Z2010 103),Z6125,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2668 124),Z7120,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z548,Z4079,Z548,Z548⟩,⟨Z1355,Z5235,Z1355,Z1355⟩,⟨Z2211,(R (R Z6454 u34 34) u98 98),Z2211,Z2211⟩,⟨Z2865,Z7332,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z729 16),Z4354,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1493 93),Z5538,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3087 124),(R (R Z7633 u34 34) u98 98),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3489,(R (R Z7752 u34 34) u98 98),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),(R (R Z4703 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1835,(R (R Z5858 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6909,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,Z5092,Z1201,Z1201⟩,⟨Z2042,(R (R Z6196 u34 34) u98 98),Z2042,Z2042⟩,⟨Z2764,Z7148,Z2764,Z2764⟩⟩,⟨⟨Z569,Z4122,Z569,Z569⟩,⟨Z1402,(R (R Z5275 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2236,Z6501,Z2236,Z2236⟩,⟨Z2883,(R (R Z7356 u34 34) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4430,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1531 93),Z5597,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6748,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3103 124),(R (R Z7651 u34 34) u98 98),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,Z7687,(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4516,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z6799,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3563,Z7800,Z267⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R (R Z6996 u34 34) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,⟨Z1242,Z5142,Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z6292,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,(R (R Z7238 u34 34) u98 98),Z2820,Z2820⟩⟩,⟨⟨Z599,(R (R Z4184 u62 62) u126 126),Z599,Z599⟩,⟨(R u124 Z1446 124),Z5454,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2272,(R (R Z6546 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u124 Z2976 124),(R (R Z7525 u34 34) u98 98),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,Z7709,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4564,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),Z5724,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2475,Z6837,Z2475,Z2475⟩⟩,⟨⟨Z340,Z3620,Z340,Z340⟩,⟨Z1140,Z5006,Z1140,Z1140⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨Z2626,Z7095,Z2626,Z2626⟩⟩,⟨⟨Z533,Z3884,Z533,Z533⟩,⟨Z1323,(R (R Z5181 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z2183 u98 98),Z6416,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2845,Z7264,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4240,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),(R (R Z7589 u34 34) u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,(R (R Z7740 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z4660,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),(R (R Z5788 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2507 113),Z6857,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3707,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1172,Z5059,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z6136,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7129 u34 34) u98 98),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,⟨Z1359,Z5247,Z1359,Z1359⟩,⟨Z2218,Z6468,Z2218,Z2218⟩,⟨Z2869,Z7336,Z2869,Z2869⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4364 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3091 124),Z7638,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3500,(R (R Z7757 u34 34) u98 98),(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),(R (R Z4716 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1840 u34 34),(R (R Z5871 u62 62) u126 126),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u49 Z2523 49),(R (R Z6961 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3767,Z471,Z471⟩,⟨(R u8 Z1209 8),Z5104,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2046 8),Z6228,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2776,Z7156,Z2776,Z2776⟩⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,⟨Z1409,Z5299,Z1409,Z1409⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,⟨Z2888,(R (R Z7361 u34 34) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4462 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1554 29),Z5602,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6755,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3274,(R (R Z7691 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4532,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1606,(R (R Z5678 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2424 109),Z6811,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z290,Z3581,Z7828,Z290⟩,⟨Z1121,Z4975,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6000,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z7009,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z3853,Z506,Z506⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),Z7242,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z606,Z4203,Z606,Z606⟩,⟨(R u84 Z1450 84),(R (R Z5462 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2276 124),(R (R Z6556 u34 34) u98 98),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2997 u126 126),Z7548,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7716,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4583 u62 62) u126 126),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5741 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6841 u34 34) u98 98),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3649,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1145,Z5011,Z1145,Z1145⟩,⟨Z1974,(R (R Z6064 u34 34) u98 98),Z1974,Z1974⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7108 u34 34) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z539,Z4052,Z539,Z539⟩,⟨Z1342,(R (R Z5188 u62 62) u126 126),Z1342,Z1342⟩,⟨(R Z2187 u98 98),Z6426,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2851,Z7277,Z2851,Z2851⟩⟩,⟨⟨Z714,Z4251,Z714,Z714⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z6597,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3079 124),Z7598,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R (R Z7744 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z4680,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1815,(R (R Z5809 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z6868,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3716,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1190,Z5066,Z1190,Z1190⟩,⟨(R u103 Z2024 103),Z6154,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2713 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z561,Z4102,Z561,Z561⟩,⟨Z1369,Z5257,Z1369,Z1369⟩,⟨Z2223,Z6475,Z2223,Z2223⟩,⟨Z2873,Z7344,Z2873,Z2873⟩⟩,⟨⟨Z776,Z4380,Z776,Z776⟩,⟨(R u29 Z1501 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6719,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3095 124),(R (R Z7643 u34 34) u98 98),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z194,Z3506,(R (R Z7762 u34 34) u98 98),Z194⟩,⟨(R u93 Z1070 93),(R (R Z4732 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6974,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3795,Z482,Z482⟩,⟨Z1216,Z5115,Z1216,Z1216⟩,⟨(R u8 Z2050 8),Z6252,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2783,(R (R Z7178 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z577 16),Z4148,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨Z2244,Z6525,Z2244,Z2244⟩,⟨Z2892,Z7372,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z793 16),Z4474,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1564 29),Z5607,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6763,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3216,Z7667,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,Z7674,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4498,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6771,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3534,Z7774,(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),(R (R Z4919 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1862,Z5974,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z6982 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z491,Z3821,Z491,Z491⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨(R u103 Z2062 103),Z6264,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,(R (R Z7217 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z582 16),Z4164,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5427,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2253,(R (R Z6536 u34 34) u98 98),Z2253,Z2253⟩,⟨(R u113 Z2934 113),(R (R Z7502 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3299,Z7697,(R u65 Z32 65)⟩,⟨Z926,Z4540,Z926,Z926⟩,⟨Z1628,(R (R Z5707 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u16 Z2455 16),Z6825,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z295 u72 72),Z3594,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1133,Z4984,Z1133,Z1133⟩,⟨(R Z1946 u34 34),Z6016,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2604 113),Z7056,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨(R u93 Z1293 93),Z5161,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6388,Z2152,Z2152⟩,⟨(R u103 Z2832 103),(R (R Z7249 u34 34) u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z614 u80 80),Z4215,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1455 124),(R (R Z5479 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2281,(R (R Z6566 u34 34) u98 98),Z2281,Z2281⟩,⟨(R Z3023 u60 60),(R (R Z7568 u34 34) u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R (R Z7733 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R u84 Z1018 84),Z4599,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,(R (R Z5748 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2491 49),(R (R Z6846 u34 34) u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3656,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1155,(R (R Z5045 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z6116,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7116,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z545,Z4071,Z545,Z545⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨Z2199,Z6444,Z2199,Z2199⟩,⟨Z2859,(R (R Z7322 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z721 u80 80),Z4336,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6622,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3084 124),Z7613,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R (R Z7749 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z4694,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1826,(R (R Z5848 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2516 113),Z6896,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,Z5072,Z1198,Z1198⟩,⟨(R u103 Z2029 103),Z6184,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2734,Z7143,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4116 u62 62) u126 126),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨Z2231,(R (R Z6494 u34 34) u98 98),Z2231,Z2231⟩,⟨Z2880,(R (R Z7353 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4422,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1527 93),Z5592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6738 u34 34) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3100 124),(R (R Z7648 u34 34) u98 98),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3258,Z7681,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4508 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z6777,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3540,Z7797,(R u8 Z261 8)⟩,⟨Z1108,Z4933,Z1108,Z1108⟩,⟨(R Z1868 u98 98),Z5984,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2576 49),(R (R Z6993 u34 34) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z498,Z3827,Z498,Z498⟩,⟨Z1236,Z5138,Z1236,Z1236⟩,⟨Z2073,Z6280,Z2073,Z2073⟩,⟨(R u103 Z2816 103),Z7233,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z593,Z4172,Z593,Z593⟩,⟨(R u124 Z1443 124),Z5438,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2267 u60 60),(R (R Z6542 u34 34) u98 98),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z2970 u60 60),(R (R Z7522 u34 34) u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3309 124),Z7705,(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z4551,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),Z5716,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2469,Z6831,Z2469,Z2469⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1137,(R (R Z5000 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z7061,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,⟨Z1315,Z5174,Z1315,Z1315⟩,⟨Z2166,Z6408,Z2166,Z2166⟩,⟨Z2841,(R (R Z7253 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5497 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2286,Z6572,Z2286,Z2286⟩,⟨(R u124 Z3030 124),(R (R Z7578 u34 34) u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R (R Z7737 u34 34) u98 98),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),Z4619,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1788 u39 39),(R (R Z5772 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2499 49),Z6850,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3675,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1167,(R (R Z5052 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2011 103),Z6128,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7121,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z550,Z4080,Z550,Z550⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨Z2212,(R (R Z6456 u34 34) u98 98),Z2212,Z2212⟩,⟨Z2866,(R (R Z7333 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z731 16),Z4356,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 Z1494 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6644,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3088 124),Z7634,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3493,(R (R Z7753 u34 34) u98 98),(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),(R (R Z4704 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1836,(R (R Z5862 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u113 Z2520 113),Z6912,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3758,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1203,Z5098,Z1203,Z1203⟩,⟨(R u8 Z2043 8),Z6200,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2770,Z7150,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z570 16),Z4123,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1406,Z5280,Z1406,Z1406⟩,⟨Z2237,Z6502,Z2237,Z2237⟩,⟨Z2885,(R (R Z7357 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4444,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1532 93),Z5598,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6752,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3104 124),Z7653,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R (R Z7688 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4519,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1594 93),Z5668,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z6801,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3572,Z7801,Z281⟩,⟨Z1116,Z4962,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5990 u34 34) u98 98),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),(R (R Z6997 u34 34) u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z502,Z3843,Z502,Z502⟩,⟨(R u84 Z1245 84),Z5143,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2110 109),Z6352,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2821 103),Z7239,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z600,Z4187,Z600,Z600⟩,⟨(R u84 Z1447 84),Z5455,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2273,(R (R Z6548 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u124 Z2986 124),(R (R Z7530 u34 34) u98 98),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z7710,(R u65 Z63 65)⟩,⟨(R u84 Z967 84),Z4568,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1657 u80 80),Z5733,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2478,Z6838,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z341 103),Z3642,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1142,Z5007,Z1142,Z1142⟩,⟨(R Z1971 u98 98),Z6056,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2628,(R (R Z7097 u34 34) u98 98),Z2628,Z2628⟩⟩,⟨⟨Z535,Z3885,Z535,Z535⟩,⟨Z1327,Z5183,Z1327,Z1327⟩,⟨(R Z2184 u98 98),Z6418,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2846,Z7265,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4246 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),(R (R Z7590 u34 34) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,(R (R Z7741 u34 34) u98 98),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),(R (R Z4667 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1800,(R (R Z5800 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z6858,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3708,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1180,Z5061,Z1180,Z1180⟩,⟨(R u103 Z2019 103),Z6140,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2681,(R (R Z7130 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2219,Z6470,Z2219,Z2219⟩,⟨Z2870,Z7341,Z2870,Z2870⟩⟩,⟨⟨(R Z772 u80 80),Z4376,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3092 124),Z7640,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z182,Z3501,(R (R Z7758 u34 34) u98 98),Z182⟩,⟨Z1042,Z4720,Z1042,Z1042⟩,⟨(R Z1841 u34 34),Z5938,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u49 Z2524 49),Z6966,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨Z1210,Z5110,Z1210,Z1210⟩,⟨Z2047,Z6240,Z2047,Z2047⟩,⟨Z2779,Z7158,Z2779,Z2779⟩⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,⟨Z1410,(R (R Z5301 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2241,Z6509,Z2241,Z2241⟩,⟨Z2889,Z7362,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4463 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1555 29),Z5603,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6756,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7662,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3284,(R (R Z7692 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4534,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u16 Z1623 16),Z5694,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2435,(R (R Z6819 u34 34) u98 98),Z2435,Z2435⟩⟩,⟨⟨Z291,Z3582,Z7833,Z291⟩,⟨Z1122,(R (R Z4977 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u109 Z1917 109),Z6002,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),Z7011,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,⟨(R u93 Z1281 93),Z5148,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z6364 u34 34) u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z7243,Z2828,Z2828⟩⟩,⟨⟨Z607,Z4207,Z607,Z607⟩,⟨Z1451,Z5464,Z1451,Z1451⟩,⟨Z2277,(R (R Z6558 u34 34) u98 98),Z2277,Z2277⟩,⟨Z2999,Z7549,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z7717,(R u65 Z69 65)⟩,⟨Z980,(R (R Z4584 u62 62) u126 126),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z6842 u34 34) u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z345 103),Z3651,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1146,Z5016,Z1146,Z1146⟩,⟨(R Z1975 u98 98),Z6068,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7111,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z541,Z4054,Z541,Z541⟩,⟨Z1343,(R (R Z5192 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2188 u98 98),Z6432,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2852,Z7291,Z2852,Z2852⟩⟩,⟨⟨Z715,Z4252,Z715,Z715⟩,⟨(R u93 Z1486 93),Z5522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6600,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3080 124),Z7601,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R (R Z7745 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),(R (R Z4686 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R (R Z5812 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3718,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨(R u103 Z2025 103),Z6156,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2714 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z562,Z4107,Z562,Z562⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨Z2224,Z6476,Z2224,Z2224⟩,⟨Z2874,Z7345,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z778 16),Z4402,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1502 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6720,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3096 124),(R (R Z7644 u34 34) u98 98),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3527,(R (R Z7765 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4904,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z5962,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6975,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,Z3797,Z485,Z485⟩,⟨(R u8 Z1217 8),Z5116,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2057 103),(R (R Z6254 u34 34) u98 98),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2784 u126 126),Z7179,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z578 16),Z4151,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1416,(R (R Z5308 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2246,Z6526,Z2246,Z2246⟩,⟨(R u49 Z2895 49),Z7375,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4475,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6766,Z2382,Z2382⟩,⟨Z3232,Z7668,Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3242,Z7677,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4500,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z6772,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,Z7776,(R u65 Z233 65)⟩,⟨Z1091,Z4922,Z1091,Z1091⟩,⟨(R Z1865 u98 98),Z5976,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2557 113),Z6984,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨Z1231,Z5131,Z1231,Z1231⟩,⟨(R u103 Z2064 103),Z6268,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2802,Z7227,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z583 16),Z4167,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,(R (R Z5429 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2255,(R (R Z6538 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u113 Z2939 113),Z7507,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3300,Z7698,(R u65 Z34 65)⟩,⟨Z927,(R (R Z4546 u62 62) u126 126),Z927,Z927⟩,⟨Z1639,Z5711,Z1639,Z1639⟩,⟨Z2456,Z6828,Z2456,Z2456⟩⟩,⟨⟨(R Z296 u72 72),Z3595,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1134,(R (R Z4989 u62 62) u126 126),Z1134,Z1134⟩,⟨(R Z1947 u34 34),Z6018,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2612 113),Z7057,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u93 Z1299 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u34 34),Z6392,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u103 Z2833 103),(R (R Z7250 u34 34) u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z616 u80 80),Z4219,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u84 Z1456 84),Z5480,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2283,(R (R Z6568 u34 34) u98 98),Z2283,Z2283⟩,⟨(R u124 Z3026 124),Z7570,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R Z7734 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u84 Z1019 84),Z4608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1773,(R (R Z5752 u62 62) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2492 49),(R (R Z6847 u34 34) u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3671,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1158,Z5047,Z1158,Z1158⟩,⟨(R u103 Z2008 103),Z6118,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z2665 124),Z7117,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨Z2209,Z6449,Z2209,Z2209⟩,⟨Z2860,Z7323,Z2860,Z2860⟩⟩,⟨⟨Z722,Z4348,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3085 124),Z7617,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7750 u34 34) u98 98),Z141⟩,⟨(R u84 Z1035 84),Z4696,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1827,(R (R Z5852 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2517 113),Z6905,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,Z5089,Z1199,Z1199⟩,⟨Z2030,Z6188,Z2030,Z2030⟩,⟨Z2750,Z7146,Z2750,Z2750⟩⟩,⟨⟨Z567,Z4119,Z567,Z567⟩,⟨Z1386,(R (R Z5266 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2232,(R (R Z6496 u34 34) u98 98),Z2232,Z2232⟩,⟨Z2881,(R (R Z7354 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R u16 Z783 16),Z4426,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z5594,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6741,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3101 124),(R (R Z7649 u34 34) u98 98),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3260,Z7684,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5659,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z6778,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3542,Z7798,(R u8 Z262 8)⟩,⟨Z1111,(R (R Z4935 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1869,Z5985,Z1869,Z1869⟩,⟨(R u49 Z2577 49),(R (R Z6994 u34 34) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z3828,Z499,Z499⟩,⟨(R u84 Z1238 84),Z5139,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2082 u72 72),Z6284,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2817,Z7235,Z2817,Z2817⟩⟩,⟨⟨Z594,(R (R Z4182 u62 62) u126 126),Z594,Z594⟩,⟨(R u84 Z1444 84),(R (R Z5441 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,(R (R Z6543 u34 34) u98 98),Z2269,Z2269⟩,⟨(R Z2971 u62 62),(R (R Z7523 u34 34) u98 98),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3310,Z7706,(R u1 Z41 1)⟩,⟨(R Z958 u20 20),Z4552,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,Z5718,Z1654,Z1654⟩,⟨Z2472,Z6832,Z2472,Z2472⟩⟩,⟨⟨(R u8 Z308 8),Z3617,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1138,Z5002,Z1138,Z1138⟩,⟨Z1964,Z6036,Z1964,Z1964⟩,⟨(R u113 Z2616 113),Z7066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z525,Z3882,Z525,Z525⟩,⟨Z1321,(R (R Z5176 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2172,(R (R Z6410 u34 34) u98 98),Z2172,Z2172⟩,⟨Z2842,(R (R Z7255 u34 34) u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5499,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2287 124),Z6576,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3031 124),Z7581,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3399,(R (R Z7738 u34 34) u98 98),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),Z4652,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R (R Z5781 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6855,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3677,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1169,(R (R Z5056 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u103 Z2012 103),(R (R Z6130 u34 34) u98 98),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z2671 124),Z7127,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨Z2215,Z6460,Z2215,Z2215⟩,⟨Z2867,Z7334,Z2867,Z2867⟩⟩,⟨⟨Z750,(R (R Z4362 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1495 93),Z5541,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6648,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3089 124),Z7635,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z176,Z3496,(R (R Z7754 u34 34) u98 98),Z176⟩,⟨(R u84 Z1039 84),(R (R Z4714 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,(R (R Z5864 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6920,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z3762,Z455,Z455⟩,⟨(R u8 Z1204 8),(R (R Z5100 u62 62) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,Z6208,Z2044,Z2044⟩,⟨Z2772,Z7151,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z571 16),Z4124,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1407,(R (R Z5283 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2238,Z6504,Z2238,Z2238⟩,⟨Z2886,(R (R Z7358 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z787 16),Z4450,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),Z5599,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6753,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z7655,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3272,(R (R Z7689 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4520,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6808 u34 34) u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z282,Z3574,Z7811,Z282⟩,⟨Z1118,(R (R Z4964 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u109 Z1906 109),(R (R Z5992 u34 34) u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R (R Z6999 u34 34) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z503,Z3847,Z503,Z503⟩,⟨(R Z1251 u72 72),Z5144,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2115 109),Z6356,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,Z7240,Z2822,Z2822⟩⟩,⟨⟨Z601,Z4196,Z601,Z601⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5459,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 Z2274 124),(R (R Z6550 u34 34) u98 98),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2987 124),Z7537,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z7711,(R u65 Z64 65)⟩,⟨(R u84 Z968 84),Z4570,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1658 u80 80),Z5734,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2482,(R (R Z6839 u34 34) u98 98),Z2482,Z2482⟩⟩,⟨⟨(R u103 Z342 103),Z3644,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1143,Z5008,Z1143,Z1143⟩,⟨(R Z1972 u98 98),Z6057,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7099,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3886,Z536,Z536⟩,⟨Z1330,(R (R Z5185 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2185,Z6420,Z2185,Z2185⟩,⟨Z2847,Z7269,Z2847,Z2847⟩⟩,⟨⟨Z671,(R (R Z4247 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1483 29),Z5517,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2300 45),Z6592,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3035 124),(R (R Z7591 u34 34) u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R (R Z7742 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),(R (R Z4668 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1808 103),(R (R Z5805 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3710,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1181,Z5062,Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z6146,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2682 49),(R (R Z7131 u34 34) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z4096,Z559,Z559⟩,⟨Z1362,Z5254,Z1362,Z1362⟩,⟨Z2220,Z6472,Z2220,Z2220⟩,⟨Z2871,Z7342,Z2871,Z2871⟩⟩,⟨⟨(R Z773 u80 80),Z4378,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6696,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z7641,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3503,(R (R Z7759 u34 34) u98 98),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R Z4730 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1842 u34 34),Z5946,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u49 Z2526 49),(R (R Z6972 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨(R u8 Z1211 8),Z5111,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2048 8),Z6244,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2781 u126 126),Z7163,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z575,Z4146,Z575,Z575⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,⟨Z2890,Z7369,Z2890,Z2890⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4464 u62 62) u126 126),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1556 29),Z5604,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6757,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7665,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3295 124),(R (R Z7693 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4536,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1624,(R (R Z5696 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u16 Z2451 16),Z6821,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z292,Z3585,Z7836,Z292⟩,⟨Z1124,Z4979,Z1124,Z1124⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z7013,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z508,Z3855,Z508,Z508⟩,⟨(R u93 Z1286 93),Z5152,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6368,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),Z7246,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z611,Z4210,Z611,Z611⟩,⟨(R u124 Z1452 124),Z5469,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),(R (R Z6560 u34 34) u98 98),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3012,Z7550,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3335,Z7724,(R Z87 u98 98)⟩,⟨Z988,Z4587,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2486 u80 80),(R (R Z6843 u34 34) u98 98),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u103 Z346 103),Z3652,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1147,(R (R Z5019 u62 62) u126 126),Z1147,Z1147⟩,⟨(R Z1976 u98 98),Z6084,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7112,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z542,Z4056,Z542,Z542⟩,⟨Z1346,Z5213,Z1346,Z1346⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨Z2853,Z7313,Z2853,Z2853⟩⟩,⟨⟨(R Z718 u80 80),Z4316,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2308 45),Z6608,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3081 124),Z7605,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R (R Z7746 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),(R (R Z4687 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1823,(R (R Z5816 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3719,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1195,Z5068,Z1195,Z1195⟩,⟨(R u103 Z2026 103),Z6164,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2719 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z563,Z4108,Z563,Z563⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨Z2225,Z6484,Z2225,Z2225⟩,⟨Z2875,Z7346,Z2875,Z2875⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4408,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z6721 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3097 124),(R (R Z7645 u34 34) u98 98),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3528,(R (R Z7767 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4910,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5964,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6977,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3799,Z486,Z486⟩,⟨(R u8 Z1221 8),Z5118,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 Z2058 103),(R (R Z6256 u34 34) u98 98),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2785 u126 126),Z7180,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5312 u62 62) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2247,Z6528,Z2247,Z2247⟩,⟨(R u113 Z2921 113),Z7376,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4476,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1566 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6768,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3233,Z7671,Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3245,Z7678,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4506 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5653,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6773,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3538,Z7779,Z244⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨(R Z1866 u98 98),Z5980,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2574 u98 98),Z6987,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z496,Z3825,Z496,Z496⟩,⟨(R u84 Z1232 84),Z5133,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2068,Z6272,Z2068,Z2068⟩,⟨(R Z2808 u39 39),(R (R Z7228 u34 34) u98 98),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z584 16),Z4168,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1441 84),Z5432,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2257,(R (R Z6540 u34 34) u98 98),Z2257,Z2257⟩,⟨Z2942,Z7511,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3307 124),Z7703,Z35⟩,⟨Z928,(R (R Z4547 u62 62) u126 126),Z928,Z928⟩,⟨Z1641,Z5712,Z1641,Z1641⟩,⟨Z2466,(R (R Z6829 u34 34) u98 98),Z2466,Z2466⟩⟩,⟨⟨(R Z297 u72 72),Z3596,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1135,Z4997,Z1135,Z1135⟩,⟨Z1948,Z6020,Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z7059,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨(R Z2158 u34 34),Z6396,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2835,(R (R Z7251 u34 34) u98 98),Z2835,Z2835⟩⟩,⟨⟨(R Z617 u80 80),Z4220,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5490,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2284 124),Z6569,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3028 124),Z7576,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R (R Z7735 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),(R (R Z4615 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,Z5757,Z1774,Z1774⟩,⟨(R u49 Z2494 49),Z6848,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3672,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1161,(R (R Z5049 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u103 Z2009 103),Z6120,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u84 Z2667 84),(R (R Z7118 u34 34) u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,⟨Z1354,(R (R Z5233 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2210,Z6452,Z2210,Z2210⟩,⟨Z2864,Z7324,Z2864,Z2864⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6632,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3086 124),Z7618,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3488,(R (R Z7751 u34 34) u98 98),(R u8 Z159 8)⟩,⟨(R u84 Z1036 84),(R (R Z4702 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1828,(R (R Z5855 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2518 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,Z5091,Z1200,Z1200⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨Z2763,Z7147,Z2763,Z2763⟩⟩,⟨⟨Z568,Z4120,Z568,Z568⟩,⟨Z1396,Z5267,Z1396,Z1396⟩,⟨Z2235,Z6500,Z2235,Z2235⟩,⟨Z2882,(R (R Z7355 u34 34) u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z784 16),Z4428,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6743,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),(R (R Z7650 u34 34) u98 98),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3261,Z7686,(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4515,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6796 u34 34) u98 98),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3547,Z7799,(R u8 Z263 8)⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨(R Z1870 u98 98),Z5986,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2578 49),(R (R Z6995 u34 34) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z500,Z3829,Z500,Z500⟩,⟨(R u84 Z1240 84),Z5141,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨(R u103 Z2819 103),Z7237,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z595,(R (R Z4183 u62 62) u126 126),Z595,Z595⟩,⟨Z1445,(R (R Z5452 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u124 Z2271 124),(R (R Z6544 u34 34) u98 98),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2975 124),(R (R Z7524 u34 34) u98 98),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3314 u126 126),Z7707,(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4556,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5723 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z6834,Z2473,Z2473⟩⟩,⟨⟨(R Z326 u39 39),Z3619,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1139,Z5005,Z1139,Z1139⟩,⟨Z1965,Z6048,Z1965,Z1965⟩,⟨(R u113 Z2617 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,Z3883,Z531,Z531⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨Z2175,(R (R Z6412 u34 34) u98 98),Z2175,Z2175⟩,⟨Z2844,(R (R Z7256 u34 34) u98 98),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2288 124),Z6578,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3032 124),(R (R Z7588 u34 34) u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R (R Z7739 u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z4656,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u39 39),(R (R Z5784 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2506 113),Z6856,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3679,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1170,Z5058,Z1170,Z1170⟩,⟨(R u103 Z2013 103),(R (R Z6132 u34 34) u98 98),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7128 u34 34) u98 98),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,⟨Z1358,(R (R Z5245 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2217,Z6464,Z2217,Z2217⟩,⟨Z2868,Z7335,Z2868,Z2868⟩⟩,⟨⟨Z767,(R (R Z4363 u62 62) u126 126),Z767,Z767⟩,⟨(R u93 Z1496 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6660,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3090 124),Z7636,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3498,(R (R Z7756 u34 34) u98 98),(R u84 Z177 84)⟩,⟨(R u84 Z1040 84),(R (R Z4715 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,(R (R Z5868 u62 62) u126 126),Z1838,Z1838⟩,⟨Z2522,Z6927,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨Z1205,Z5101,Z1205,Z1205⟩,⟨(R u8 Z2045 8),Z6224,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2773,Z7152,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z572 16),Z4132,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1408,(R (R Z5296 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2239,Z6505,Z2239,Z2239⟩,⟨Z2887,(R (R Z7360 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4456,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R (R Z6754 u34 34) u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7658,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3273,(R (R Z7690 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4528,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1604,Z5675,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6809,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z283,Z3575,Z7817,Z283⟩,⟨Z1119,Z4968,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5996,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2588 49),(R (R Z7000 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z504,Z3850,Z504,Z504⟩,⟨Z1254,(R (R Z5146 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6360,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2823 103),Z7241,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z605,Z4200,Z605,Z605⟩,⟨(R u124 Z1449 124),Z5460,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2275,(R (R Z6552 u34 34) u98 98),Z2275,Z2275⟩,⟨(R u124 Z2988 124),Z7547,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7714,(R u65 Z66 65)⟩,⟨(R u84 Z969 84),Z4576,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5736 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z6840 u34 34) u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z343,Z3647,Z343,Z343⟩,⟨Z1144,(R (R Z5010 u62 62) u126 126),Z1144,Z1144⟩,⟨(R Z1973 u98 98),(R (R Z6062 u34 34) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2651 u20 20),Z7107,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z537,Z4051,Z537,Z537⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨(R Z2186 u98 98),Z6424,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2849,Z7272,Z2849,Z2849⟩⟩,⟨⟨Z696,(R (R Z4248 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6596,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,(R (R Z7596 u34 34) u98 98),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R (R Z7743 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z4676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1809 103),Z5807,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2510 113),Z6867,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3712,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1184,Z5064,Z1184,Z1184⟩,⟨(R u103 Z2022 103),Z6152,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),(R (R Z7132 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,⟨Z1368,(R (R Z5256 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2222,Z6473,Z2222,Z2222⟩,⟨Z2872,(R (R Z7343 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z774 u80 80),Z4379,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6704,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3094 124),Z7642,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3505,(R (R Z7761 u34 34) u98 98),(R Z189 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z4731 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1844 u34 34),Z5956,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2529 49),Z6973,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨(R u8 Z1215 8),(R (R Z5113 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2049 8),Z6248,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2782 u126 126),Z7177,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4147,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1413,(R (R Z5305 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2243,Z6524,Z2243,Z2243⟩,⟨Z2891,Z7370,Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4472,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1557 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6759,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,Z7666,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 Z3296 124),(R (R Z7695 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4538,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1625 16),(R (R Z5700 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2453 16),Z6822,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z293,Z3589,Z7839,Z293⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z7016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z509,Z3857,Z509,Z509⟩,⟨(R u93 Z1287 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6376,Z2133,Z2133⟩,⟨(R u103 Z2830 103),Z7247,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z612 u80 80),Z4211,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1453 84),(R (R Z5471 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2279,(R (R Z6562 u34 34) u98 98),Z2279,Z2279⟩,⟨Z3018,Z7551,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7729,Z88⟩,⟨(R u84 Z1016 84),Z4588,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5745 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2487 u80 80),(R (R Z6844 u34 34) u98 98),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3653,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1148,(R (R Z5027 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u103 Z2004 103),Z6096,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2659 124),Z7113,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z543,Z4064,Z543,Z543⟩,⟨Z1347,Z5218,Z1347,Z1347⟩,⟨Z2197,Z6436,Z2197,Z2197⟩,⟨Z2855,Z7318,Z2855,Z2855⟩⟩,⟨⟨(R Z719 u80 80),Z4326,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),Z5528,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2310 45),Z6616,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3082 124),Z7607,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R (R Z7747 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),(R (R Z4688 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1824,(R (R Z5841 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3722,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1196,Z5069,Z1196,Z1196⟩,⟨(R u103 Z2027 103),Z6170,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2720 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,(R (R Z4114 u62 62) u126 126),Z564,Z564⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨Z2229,Z6488,Z2229,Z2229⟩,⟨Z2876,Z7347,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4414 u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1506 29),Z5587,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6723,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3098 124),(R (R Z7646 u34 34) u98 98),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3531,Z7769,(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z4911,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6978,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3800,Z488,Z488⟩,⟨(R Z1223 u20 20),Z5122,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2059 103),Z6260,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2786 u126 126),Z7181,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z580,Z4155,Z580,Z580⟩,⟨(R (R Z1437 u20 20) u60 60),Z5420,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2249,Z6530,Z2249,Z2249⟩,⟨(R u113 Z2927 113),Z7388,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4492,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1568 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R (R Z6769 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3234,Z7672,Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31837 ok31837)
