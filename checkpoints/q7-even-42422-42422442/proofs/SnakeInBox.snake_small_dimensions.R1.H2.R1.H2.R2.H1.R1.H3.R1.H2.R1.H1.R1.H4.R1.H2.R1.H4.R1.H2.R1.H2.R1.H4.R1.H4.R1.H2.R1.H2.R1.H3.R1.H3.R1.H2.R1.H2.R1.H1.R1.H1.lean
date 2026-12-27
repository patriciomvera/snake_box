import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 9076734941847163109446) (lf 57349)) (node (lf 59926403964965) (lf 918833285130903604) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 9150395795362336374814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 8560027915313891016712) (lf 1597603) (lf 1597603))) (node (node (lf 13422895238) (lf 3457353) (lf 13422895238) (lf 13422895238)) (node (lf 131953275027628) (lf 963886879429279828) (lf 131953275027628) (lf 131953275027628)) (node (lf 62127843434573) (lf 9150368781461153497132) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792429645) (lf 9002839847275296391180) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 954862087049461892) (lf 10940022812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 12885426216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9150503894947532996662) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582389332) (lf 7674674279463350894614) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12886196380) (lf 954852741669879836) (lf 12886196380) (lf 12886196380)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 738675560167014408) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 7969822193439333613606) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 1080963973643788342) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874249) (lf 9150503881753393463326) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8707655911099364409352) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 1135024762163740739) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 7084369475098456277038) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057627309) (lf 6124994653782087483412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 12215148598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 11543363628) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882121) (lf 9150485886046581620800) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664461493) (lf 8560262110191096102934) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 918821190502998046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 14227767374) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 936833944711200790) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389566557) (lf 9002839867066505691184) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 1080962874132037672) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1135043458626453624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 7379562419573154644020) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 9002803822876323872788) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 14227767363) (lf 237595) (lf 237595)) (node (lf 136352328261812) (lf 131953073193006) (lf 136352328261812) (lf 136352328261812)) (node (lf 136904298930391) (lf 9298276011418640646208) (lf 136904298930391) (lf 136904298930391)) (node (lf 13798705064517816729654) (lf 8707655926492527198244) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 8486322024707295297670) (lf 98966985670696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 136354475212896) (lf 12953559225) (lf 12953559225)) (node (lf 6510288977) (lf 1098979474550980664) (lf 6510288977) (lf 6510288977)) (node (lf 8389599297) (lf 1062950674377506872) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 112155421147203) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 1008916274136809512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 1098953083654619144) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3557007381) (lf 3309941) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254355) (lf 8855401024664405458996) (lf 65426915254355) (lf 65426915254355)) (node (lf 132506990739632) (lf 6493992586751244533782) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 112162400469046) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1117009263874179150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147509) (lf 7969885242734605287460) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112224777) (lf 1008900880973979692) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 7822320292945868685340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942115) (lf 6493929528659879837704) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 936857579513495620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 9002983994349209714758) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 1116991674574110772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453641) (lf 819741998834958366) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181))) (node (node (lf 80396297311661228071944203) (lf 3457357) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 1008922877850550356) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 7527136367765052981292) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 6493929531958414721038) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691175955) (lf 10603749406) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 14227767336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 8855392018564662329398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187076642734132) (lf 828744802190688278) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15033958558) (lf 1080949679992627228) (lf 15033958558) (lf 15033958558)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 891797947497889800) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 972868784883269670) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 900825489529700416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 9150539910550412492830) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 7674674271766769500168) (lf 7986815079) (lf 7986815079))) (node (node (lf 918820095354028164) (lf 3440987) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 1117015865977405536) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 7527136368864564609070) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 7674521155976508391444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393673) (lf 12885450816) (lf 3825393673) (lf 3825393673)) (node (lf 8120639541) (lf 131952938975276) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 8855355995265201438784) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298276040563618513076) (lf 6494001601647080685604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1026915284114751620) (lf 963859941058854942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 16643981390) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1044920335768289302) (lf 6510338079) (lf 6510338079)) (node (lf 139104597410012) (lf 1044931877553078320) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 1080971125838446656) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 100060793061416) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 9002902895471056437256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95668115988614) (lf 3342697) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 8855301945472603127860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 8707691946493453205524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302683) (lf 14362894422) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 136903762026697) (lf 8855401035659521736776) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130791) (lf 7674674287159932289060) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241189) (lf 109964249595944) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 972886381565771846) (lf 15101305049) (lf 15101305049)) (node (lf 8121098337) (lf 7969885253729721565240) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 1080976068271767619) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806791) (lf 1008918473160097832) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621449416) (lf 7969669056758351577100) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46732801187861) (lf 3309943) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 112160789856286) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 9002749780780306956310) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 89620666974236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 9150548947436481200212) (lf 1810587) (lf 1810587)) (node (lf 8121147449) (lf 936838889829171236) (lf 8121147449) (lf 8121147449))) (node (node (lf 57728185999369) (lf 810743594935025710) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834057990151) (lf 810734797835272222) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 7674521149379438624776) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1107994367903711300) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 9002983999846767853648) (lf 1597573)) (node (lf 97318390292621) (lf 100060793167926) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852101) (lf 9297978755151535980574) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1117009268907638868) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 8265042159511796252716) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639757) (lf 7674584203072756809742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 16643981352) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8855401025763917086774) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 972859988790247446) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 783713201077731358) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 138551887888456) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 747682760227078164) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 972868786359828518) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 105558351306816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 9298239963929923944478) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 9002839845076273135624) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707908) (lf 3375457) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447573) (lf 1117024659922944112) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 9298023799943902789678) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 7674584206371291693076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972860937) (lf 13423370312) (lf 5972860937) (lf 5972860937)) (node (lf 106115288719541) (lf 100067235512366) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 8855392024062220468288) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040562678857908) (lf 8560036937906308562980) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88859811084653856798556166) (lf 1008913529518686238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 131955623329876) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 828752501791981604) (lf 15101321431) (lf 15101321431)) (node (lf 1139544861982818492) (lf 8707836077074692112432) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 1135012670153392192) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 900825483422728232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 8707800026287440527368) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 117658213859356) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237781) (lf 8265042163909842763828) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722499121) (lf 972858889278619668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020865789331144716) (lf 15033983072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007667) (lf 116560312827956) (lf 1007667) (lf 1007667)) (node (lf 1117012018962530504) (lf 9298276015816687157320) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905775308983) (lf 828752498772082724) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31338833174537) (lf 123156241842216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 1080949679992406044) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 7969633025762309292040) (lf 843877) (lf 843877)) (node (lf 1729450434685173824) (lf 8560226100085774745656) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 2751537159) (lf 3293509) (lf 2751537159) (lf 2751537159)) (node (lf 62126769446953) (lf 117653516173379) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197523471) (lf 1080980466318344232) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 7674584201973245181964) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 8855301946572114755638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880275) (lf 7969741119849947774998) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 810733699330375708) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 109964048269376) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9150666042126304673878) (lf 1728715) (lf 1728715)) (node (lf 8121131097) (lf 972867686848200740) (lf 8121131097) (lf 8121131097))) (node (node (lf 11745468587) (lf 107214061289518) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 1134993975837786142) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 9002686722688942260232) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1107999865461932100) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1098997064119730264) (lf 1597575)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166948361) (lf 9298023791147809767454) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 792708305771692040) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1080981565829988419) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1116987273641574444) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823949) (lf 972855590743736334) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963857191810515078) (lf 11677491246) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543159) (lf 100067101294636) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 9298276005921082507318) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028021) (lf 8560181045397803286550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 819741998096760862) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 747680004065943574) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521802424) (lf 7305739412282139934768) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 963875884313002048) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747592) (lf 810743593928343592) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 1044909887320522760) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 1135039055815114819) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 9150666020136072118318) (lf 64327403610181) (lf 64327403610181)) (node (lf 61030076637231) (lf 6789149498030877360148) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1261056275651919880) (lf 1335374) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105565532897460) (lf 11677581358) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509781) (lf 9150593972437638709312) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798705064518622167126) (lf 7305703376888051138596) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 819750800901554310) (lf 1134993975838007326) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 131955757547606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 792724804284579878) (lf 1826975) (lf 1826975)) (node (lf 1818814) (lf 891813885987291192) (lf 1818814) (lf 1818814)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 109956397858883) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323533) (lf 918844280247222312) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 972852293685411848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 138548935098396) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109332) (lf 8855355988668131672116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507057856689) (lf 7969885233938512265236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537312397) (lf 16644333688) (lf 10537312397) (lf 10537312397)) (node (lf 1548459) (lf 136351522422836) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 9150539935839179931724) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 972867685371641892) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786647049) (lf 138549404860456) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734143692805) (lf 7379562406379015110684) (lf 46734143692805) (lf 46734143692805)) (node (lf 942183) (lf 7305577260705321746440) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 8707836081472738623544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9195012228) (lf 3227975) (lf 9195012228) (lf 9195012228)) (node (lf 132504104607919) (lf 131954482479182) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644899552838074382) (lf 1080987063388209192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478797) (lf 7305658327697637818380) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136283269) (lf 3441021) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 11543085096) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 9150485880549023481910) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867093) (lf 792716005171658774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12953313437) (lf 864776894858919964) (lf 12953313437) (lf 12953313437)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 9298240000213807661152) (lf 6510321749) (lf 6510321749)) (node (lf 8121032793) (lf 7969786164642314584102) (lf 8121032793) (lf 8121032793))) (node (node (lf 15772016811) (lf 1135002771931029550) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 783713201815928862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 738665110243147784) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 1098997064119550020) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 8560262136579375169606) (lf 90117)) (node (lf 59926672416805) (lf 98961281540148) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 9297969747952281223198) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13422895236) (lf 3375437) (lf 13422895236) (lf 13422895236)) (node (lf 1080969475564880044) (lf 963886874261880899) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412361) (lf 7084360466799689891884) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792233005) (lf 972854491232108556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 13422362664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 9298077847537477845046) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389300) (lf 7969822184643240591382) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15033680028) (lf 954848888547205148) (lf 15033680028) (lf 15033680028)) (node (lf 12953559197) (lf 112163608428616) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 747682759421771784) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554777) (lf 8560118003799113007142) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 1116992771199623222) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745161) (lf 9298077834343338311710) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 9002803816279254106120) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3539287) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 1080987063388209219) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430984) (lf 7379517380278345973806) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127590605) (lf 6493929535256949604372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 12214362166) (lf 1543675913) (lf 1543675913)) (node (lf 4362543157) (lf 116559775957036) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 9298059838636526469184) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 8707836062781040951318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 86866653634590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 14362001486) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 972859988789911574) (lf 1826911) (lf 1826911)) (node (lf 8389500989) (lf 9076626843361478115376) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 1008913531800387648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 1116991671687872552) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927))) (node (node (lf 86871016292486) (lf 3211625) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 7527136372163099492404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 828743699860488212) (lf 7584211053) (lf 7584211053))) (node (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 499763) (lf 136351119769646) (lf 499763) (lf 499763)) (node (lf 136903762043081) (lf 8855355999663247949896) (lf 136903762043081) (lf 136903762043081)) (node (lf 13798700558169410289718) (lf 9002803831672416895012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 26940786663461) (lf 100066497314856) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 138553498501216) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 1107986673805738040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389533793) (lf 1098979471933341752) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 954875276826345539) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464460) (lf 1080973869248479272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992019110461640) (lf 6051171644292049518604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704491029) (lf 3162487) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 100066161770526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 8855446060660679245876) (lf 65426915254343) (lf 65426915254343)) (node (lf 132506990543024) (lf 6789140491931134230550) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 12214452278) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1008923970718318670) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 7969930278730879074340) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31339370061833) (lf 1080958476085649452) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 8855337961075482624028) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 6789077433839769534472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 972886377069330500) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 8560262142076933308496) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1116991671687995444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745223) (lf 8264961087021922041886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 747672309497905160) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3539277) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 1080980466318344259) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 7822284272944942678060) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 6789077437138304417806) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838659603) (lf 13087522846) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 14362001448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9150539923744552026166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028083) (lf 9002839852772854530070) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15033958556) (lf 1116978477548462108) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 123158724870216) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 972862740790706184) (lf 8389369885) (lf 8389369885)) (node (lf 136905775325369) (lf 7969885243834116915238) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 918839888039215168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 8265105202209998159902) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 7969822176946659196936) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 1135030262339436640) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 7822284274044454305838) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368016167084) (lf 7969669061156398088212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877321) (lf 13087801408) (lf 5972877321) (lf 5972877321)) (node (lf 4362543145) (lf 136350985551916) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 9150503900445091135552) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618382004) (lf 6789149506826970382372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026919682161262724) (lf 963857187447791646) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292319) (lf 16912449614) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1107970730551590934) (lf 6376054863) (lf 6376054863)) (node (lf 139104597409980) (lf 1062946276330995760) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 1116998271643877440) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 1008906378532012072) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 9076689871766028861448) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783713206178758790) (lf 3178861) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 9150449850652492824628) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 9076626827968315326484) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269907) (lf 15033172003) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 109963242962996) (lf 516139) (lf 516139)) (node (lf 136904298930377) (lf 9298122893429356281928) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 7969822192339821985828) (lf 16712130775) (lf 16712130775))) (node (node (lf 31339370061863) (lf 116559171977256) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 6715326497336932417564) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1044943973456347206) (lf 15101305041) (lf 15101305041)) (node (lf 8121098305) (lf 8560181064089500958776) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 1117004865827602499) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523106831) (lf 1080976068271767592) (lf 44535523106831) (lf 44535523106831)) (node (lf 1925227) (lf 6493992581253686394892) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 3342711) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091751) (lf 10603839518) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 864791189248278582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 6494001593950499291158) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 783715955829489692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 131953610063926) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 9150666041026793046100) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 9002947946860493013028) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1400875) (lf 864786796906020910) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 86866653413406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 7969669054559328321544) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 972891874627551300) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 9003074071839315427408) (lf 1138823)) (node (lf 130304007577771) (lf 954863182198366262) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 7527136360068471586846) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1135023665269669972) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 8855337969871575646252) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639725) (lf 7969732108252646506510) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 11543273516) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 16912449576) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 8855446061760190873654) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706483601589) (lf 1044917583901917206) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 810737553727979550) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 13690847308) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 828747553519894548) (lf 15101304989) (lf 15101304989)) (node (lf 136904835801273) (lf 9002983976757023670310) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 107215269249088) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 9298275992726942973982) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 891787497708224520) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 1117024657037197379) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 9150503890549486485550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007367613317292) (lf 7969732111551181389844) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155861) (lf 13691543628) (lf 5973155861) (lf 5973155861)) (node (lf 136901614297269) (lf 105564793733166) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288969) (lf 9150539929242110165056) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 8707610890496253411364) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 1080950779504255006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 136353669906516) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 936838887815544859) (lf 1843423) (lf 1843423)) (node (lf 2015454) (lf 972874283917967408) (lf 2015454) (lf 2015454)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 2617434119) (lf 2617434119)) (node (lf 855780697969082534) (lf 1135012667535679552) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 100344827939109294114947084) (lf 1008911876090232872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 9076734907762302648328) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 8855337974269622157364) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161841) (lf 1044916484390289428) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164998020038606868) (lf 16107462768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 117659824472116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867454570696) (lf 1117004865827618892) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577880279) (lf 9002839860469435924516) (lf 16577880279) (lf 16577880279))) (node (node (lf 57728185999399) (lf 123158389325864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 9150368772665060474908) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 5534689829625983565832) (lf 942181) (lf 942181)) (node (lf 1729448235124916288) (lf 8707800052675719594040) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 2751537157) (lf 3342661) (lf 2751537157) (lf 2751537157)) (node (lf 11216124835161333678120) (lf 123156241842254) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100949364644900102929465414) (lf 1008923970718318632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707601870102859120652) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3375485) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 131951999451166) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 9150449851752004452406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 6789194535126662774806) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579351) (lf 819744752848519196) (lf 14966579351) (lf 14966579351)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 9298239994716249522262) (lf 1663131) (lf 1663131)) (node (lf 8121131065) (lf 9002983975657512042532) (lf 8121131065) (lf 8121131065))) (node (node (lf 11611234443) (lf 1008901984982138926) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 9150359766565317345310) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1044953867785797700) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1008906378532118582) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 918821190637289502) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7305703361494888349704) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 3539285) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 1117010363385823299) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 8265096202707324796972) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823917) (lf 7969885230639977381902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851410) (lf 13087653934) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524816023607) (lf 105564659515436) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 7527172407557188288576) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641205941) (lf 7969930271034297679894) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078370853) (lf 864780749256523806) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 747682760361295894) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 7969822198936891752496) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 963875879145463872) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258696) (lf 864790088797028392) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577798375) (lf 1062924286098440200) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863866925062) (lf 3539297) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460757) (lf 1135039060579942512) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 9298276001523035996206) (lf 48933972254741) (lf 48933972254741)) (node (lf 61029808201775) (lf 7969741118750436147220) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1261056277933637652) (lf 639043) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1116998273120780468) (lf 116559910174766) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441764553) (lf 9298167925027583557696) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798705064518622167094) (lf 7674638258362913259556) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1035927981531652258) (lf 107213926793256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575609) (lf 136353804124246) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 828753601303609382) (lf 1843297) (lf 1843297)) (node (lf 16510599358) (lf 936849882932084792) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 109964249645128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472298815690) (lf 109956397858856) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835899593) (lf 9002983960264349253640) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 10603528222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1116991671688085556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057660081) (lf 8560181044298291658772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684861589) (lf 16643981379) (lf 12684861589) (lf 12684861589)) (node (lf 1548443) (lf 138550545711156) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 9150666036628746534988) (lf 778323) (lf 778323)) (node (lf 16577650871) (lf 1062939679261229092) (lf 16577650871) (lf 16577650871))) (node (node (lf 57727649128485) (lf 138551552344104) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 7527136358968959959068) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 7674512142180183867400) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 9002983986652628320312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109960357789828) (lf 3260743) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607917) (lf 136347495546947) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 1117024657037197352) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 747674511339733004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 11677319208) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653084887) (lf 9298059833138968330294) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727597867061) (lf 9002803823975835500566) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15100797085) (lf 918820090991370268) (lf 15100797085) (lf 15100797085)) (node (lf 8389107757) (lf 123158187999296) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 9298276029010826690656) (lf 6510321741) (lf 6510321741)) (node (lf 8121032761) (lf 8560081975002093977638) (lf 8121032761) (lf 8121032761))) (node (node (lf 8633859947400709554314) (lf 1135014320159031342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9150368773764572102686) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 7969930297422576746566) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155659) (lf 3424537) (lf 8707836089169320017990) (lf 155659)) (node (lf 90671650296583557193433100) (lf 954862087988478004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852103) (lf 7084369466302363254814) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 131954281685166) (lf 963886881576763476) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843434569) (lf 8264952087519248678956) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630956) (lf 6051207674188580175886) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087519248516) (lf 13087506460) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 13690830888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1116992771199713334) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582258228) (lf 8560117995003019984918) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 123158188507292) (lf 963856087936163868) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 13422411848) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 792718755695558664) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554745) (lf 8707691956389057855526) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1135007172595253302) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527523827993837576) (lf 1116979577060179998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 828737102790721544) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 1117015863829921888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898653896) (lf 8264961095818015064110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127590573) (lf 6789077440436839301140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393685) (lf 13087719478) (lf 3825393685) (lf 3825393685)) (node (lf 66524816023605) (lf 117659287601196) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 7822338327135587500096) (lf 8120901719) (lf 8120901719)) (node (lf 134705544077493) (lf 972859990266806294) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810742502000967812) (lf 954852741804097566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575583) (lf 15033172046) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 972862741730230294) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 891809487940780080) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 1080969474624847936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 864791188308672552) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3228009) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 98966515908636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 7822284277342989189172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 7305739396888977145876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 221195) (lf 14362632278) (lf 221195) (lf 221195)) (node (lf 499755) (lf 138550143057966) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 8265096218100487585864) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130803) (lf 828752495953510436) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 105564055535656) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953526449) (lf 136355548954736) (lf 12953526449) (lf 12953526449)) (node (lf 15101321433) (lf 108862053597252) (lf 15101321433) (lf 15101321433)) (node (lf 8389533761) (lf 1107986671322300472) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 963882476215304259) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062970472298815628) (lf 1117002666804314152) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1117020816129425608) (lf 6124958620587021942796) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3556941829) (lf 3211639) (lf 3556941829) (lf 3556941829)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 9150666023434607001652) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506722107568) (lf 7674584207470803320854) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10551816850382935736334) (lf 734173611149213724) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1117024657037197390) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 8560226089090658467876) (lf 8121147497) (lf 8121147497))) (node (node (lf 57728186064937) (lf 1116987273641484332) (lf 57728186064937) (lf 57728186064937)) (node (lf 47834058006599) (lf 1116978477548552220) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 675614715459846152) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1044943972181000260) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 8707836094666878156880) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 1135006073083625524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 8855256897381701435422) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 7305658325498614562824) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 1117009266760155220) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 8265006130714777223212) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 7969669057857863204878) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 1335336) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 15033172008) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 9298113876334496874550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641320629) (lf 891795194289618966) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 1134992876326379548) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 131954818023496) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 675618017685717006) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 7969930279830390702118) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 918839882200670272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 8855401012569777553438) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707914) (lf 3539291) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 1135030259721961539) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 8855301942174068244526) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 6493992585651732906004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5973155863) (lf 13423108168) (lf 5973155863) (lf 5973155863)) (node (lf 8120705081) (lf 138550008840236) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 9298077853035035983936) (lf 5973385289) (lf 5973385289)) (node (lf 9150688575524852891828) (lf 7674593222366639472676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368103) (lf 1008895937332641822) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 117661971955796) (lf 1564855) (lf 1564855)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 139104597278908) (lf 7969885249331675054128) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155303) (lf 1116998268757762112) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 1080963973643681832) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820872) (lf 7969930263337716285448) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 112160655638556) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 9298023803242437673012) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 891794094777991188) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 112162266251316) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 9150666034429723279432) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16712130743) (lf 8560118002699601379364) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786663433) (lf 116561319460904) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 7084261378811794538524) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 1098997064119549979) (lf 15101272273) (lf 15101272273)) (node (lf 8120967233) (lf 8707755016679445807160) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695672361) (lf 116553870327875) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028331806735) (lf 1117004865827602472) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 116558836432926) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 7822284278442500816950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 6789149499130388987926) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 783712101566103580) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 136351656640566) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9298239993616737894484) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 9076734923155465437220) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3154485291) (lf 864786790463569966) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 954849988058611742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 8559964864919107715080) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1044949469739221060) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1062968266698096728) (lf 1204359)) (node (lf 95119232770189) (lf 963870386754863158) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 8855301933377975222302) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 9002758780282980319240) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 1008923970718318659) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 8265060173910305767468) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307900154029) (lf 6494001589552452780046) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279781031942) (lf 13087637548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136309) (lf 95669054717996) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 9150666024534118629430) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104933028069) (lf 7674737329858134196246) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400995) (lf 810734798842003486) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 972862741596012564) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 8707908129171172032550) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 954868685058244672) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044953874766045382) (lf 864785690750451752) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798663) (lf 936823494653018120) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863536651) (lf 3440993) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973625493) (lf 1117024662070427760) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1116988373153202222) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 8707601874500905631764) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5973155849) (lf 13690830915) (lf 5973155849) (lf 5973155849)) (node (lf 136902151184567) (lf 109962840309806) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 8855401031261475225664) (lf 8120967257) (lf 8120967257)) (node (lf 66528440148023) (lf 9002758795676143108132) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88859811120685952352403462) (lf 1116979577060089886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 936838892849070116) (lf 15101321375) (lf 15101321375)) (node (lf 2015422) (lf 9002983982254581809200) (lf 2015422) (lf 2015422)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 792729753094504590) (lf 1135014321366990912) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306155323595) (lf 1080969471201902632) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487591464) (lf 8560262102494514708488) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 131951865233436) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 9298059832039456702516) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7583965233) (lf 1107966880113000468) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038606860) (lf 16107044931) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 1117015867454554312) (lf 8265096220299510841420) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16577880247) (lf 891802890871013412) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241161) (lf 131954482479144) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 7379508363183486566428) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 6493920521460625080328) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 9002947957855609290808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899282953) (lf 3162439) (lf 4899282953) (lf 4899282953)) (node (lf 106114751783085) (lf 123158389325902) (lf 106114751783085) (lf 106114751783085)) (node (lf 100948774286038799349235726) (lf 1080981565829988392) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 129758144315562) (lf 738667312084975628) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 117108525670533) (lf 3391869) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 136350046027806) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 9298023804341949300790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1108019665060905138) (lf 7305703369191469744150) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14966579343) (lf 819740898585133084) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 12885540928) (lf 4094074909) (lf 4094074909)) (node (lf 999920077649821850) (lf 9298276023513268551766) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 66528306077785) (lf 6789194543922755797030) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15772000427) (lf 1008901980485607470) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 9297933719155262193694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 6493992579054663139336) (lf 1892515) (lf 1892515)) (node (lf 3391755) (lf 1062968266563715140) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 7969786148149640167432) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 3359063) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 1117010368419266646) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 8855392013067104190508) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091597) (lf 8560262105793049591822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 12080930868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 109962706092076) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769431) (lf 7822320312737077985344) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641074869) (lf 8560226081394077073430) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414894044227608610) (lf 864777994370547742) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 136353133035596) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 828747553654112278) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 8560118009296671146032) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 963877535526600768) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 900818886352863272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 1098953083654275080) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593105864873598982) (lf 3195235) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 1135043456478969976) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 8264961099116549947444) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503521126143666995246) (lf 6789194534027151147028) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261056277933637640) (lf 1597518) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 136351858475188) (lf 117659421818926) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043093) (lf 9150666030031676768320) (lf 136903762043093) (lf 136903762043093)) (node (lf 13798705064518622036022) (lf 7969786163542802956324) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1035923583015338118) (lf 95668450738216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575601) (lf 138552827412566) (lf 12953575601) (lf 12953575601)) (node (lf 6510338137) (lf 891813889544077368) (lf 6510338137) (lf 6510338137)) (node (lf 8389599345) (lf 972878680487919672) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 1080973874818842696) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 954873077803057192) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803273) (lf 8707908112678497615880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3556941843) (lf 3195253) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716052) (lf 8265096207105371308084) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132506789224625) (lf 8560226080294565445652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832607389) (lf 16644595832) (lf 14832607389) (lf 14832607389)) (node (lf 1564851) (lf 105565330604086) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 9298239989218691383372) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 1098968476817063972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338833158153) (lf 864785697394393132) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926090784102505085681668) (lf 7822284264148849655836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942187) (lf 7969660047360073564168) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 3293511) (lf 109960357789828) (lf 109960357789828)) (node (lf 105564995961004) (lf 138549404860494) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535523156041) (lf 1135039055815114792) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 6789194529629104635916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954848892909928580) (lf 3178881) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 12080021544) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 7896125297933001785398) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 9076590800270807924758) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15101075615) (lf 918841536836894748) (lf 15101075615) (lf 15101075615)) (node (lf 8389107741) (lf 131954281152576) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 9298276037806919712880) (lf 8389402717) (lf 8389402717)) (node (lf 8120901689) (lf 9002803832771928522790) (lf 8120901689) (lf 8120901689))) (node (node (lf 1417261) (lf 819754099167117364) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7084360459103108497438) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 972886378545872966) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 1080962874132160564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 7527091324072197799966) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 6494001586253917896712) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3440973) (lf 1006739467) (lf 1006739467)) (node (lf 131954281685164) (lf 1008922871206674499) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192783) (lf 7379562415175108132908) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 6124994650483552600078) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 639016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1135007169977630774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434528969722038816768052) (lf 8707691947592964833302) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 123158188507292) (lf 1008892084880957468) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 85221278515208) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 891803990382641190) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1135007169977540662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 1134993975838097438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 7305739390291907379208) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3391835) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 1117015860944044099) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 9150404811357684154414) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 7305586274501646270484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877333) (lf 12886237248) (lf 5972877333) (lf 5972877333)) (node (lf 3825639465) (lf 123156845821996) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332425) (lf 8265060184905422045248) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040563618513108) (lf 9002983967960930648086) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026919682631049378) (lf 954849988058832926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581247) (lf 16107044942) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 972859991139221526) (lf 6510338127) (lf 6510338127)) (node (lf 139104664527037) (lf 972874282441408560) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 1080969471201927232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 900819985864507432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 8707754990291166740488) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 3309929) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 100066027552796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 7674674278363839266836) (lf 7584211049) (lf 7584211049))) (node (node (lf 1286299) (lf 14362001475) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 100067638165556) (lf 1007677) (lf 1007677)) (node (lf 136904298930389) (lf 8855392028460266979400) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775538359) (lf 7305739405685070168100) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 22542605918217) (lf 107215269134376) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 138554572243056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321425) (lf 118757658394692) (lf 15101321425) (lf 15101321425)) (node (lf 8389402689) (lf 7674737348549831868472) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688745) (lf 1008918473160097859) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523139655) (lf 1135017065582231592) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465800) (lf 7969660049559096819724) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5704687637) (lf 3252619) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 109961766567966) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 7379562420672666271798) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085497268139327664) (lf 7969732112650693017622) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10551960965571011592206) (lf 711654507528044572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 117659958689846) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810635) (lf 1135043453861691470) (lf 1810635) (lf 1810635)) (node (lf 8121147481) (lf 8707800041680603316260) (lf 8121147481) (lf 8121147481))) (node (node (lf 57727649128457) (lf 810743601377476654) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630687948871) (lf 8855392004271011168284) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 7305586267904576503816) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1098987168514752580) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 972891876104011856) (lf 1335429)) (node (lf 97318390292645) (lf 864791194952532022) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 9150404802561591132190) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 7969741112153366380552) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 1117009263874179139) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 8855301941074556616748) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 6493992582353198022670) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838725143) (lf 1597480) (lf 5838725143) (lf 5838725143)) (node (lf 35737953558581) (lf 16107044904) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 936831191234412566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 89620801191966) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 136352864600136) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 8707836071577133973542) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 105564055650368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 9150666011339979096094) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 8707691939896383438856) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 1135030264486920288) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 9150449847353957941294) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 6789140490831622602772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825377289) (lf 13422362691) (lf 3825377289) (lf 3825377289)) (node (lf 8120639529) (lf 98967723868206) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1116998268757852224) (lf 8120901717) (lf 8120901717)) (node (lf 9298262528114529304756) (lf 7969741127546529169444) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30239724216359) (lf 1008893184392585246) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 123159530176596) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 792723704772952100) (lf 6375989279) (lf 6375989279)) (node (lf 139104060407996) (lf 8560262124484747264048) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 1116999922857476160) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 1116992771199516712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820840) (lf 8560226073697495678984) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 116558702215196) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007239381) (lf 7822320306140008218676) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194609) (lf 936830091722784788) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 12080234548) (lf 417835) (lf 417835)) (node (lf 1117015867454570708) (lf 9298239987019668127816) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775440055) (lf 8707691955289546227748) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 57727649128487) (lf 117660831105064) (lf 57727649128487) (lf 57727649128487)) (node (lf 680003) (lf 9150296715071022415900) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 6493893499862860808200) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 7584096321) (lf 9002902921859335503928) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 117658683621454) (lf 62126769446957) (lf 62126769446957)) (node (lf 43435743043599) (lf 123151745400872) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 7305649320498383061004) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 117658348077086) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 7674593214670058078230) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 810737553593761820) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 138550679928886) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 9298276022413756923988) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 8707836070477622345764) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154468875) (lf 900815587818102830) (lf 3154468875) (lf 3154468875)) (node (lf 127007083520135) (lf 1116979577059868702) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 8707538817509052563464) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 1062963868517138500) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 9003074076237361938520) (lf 1335431)) (node (lf 130303739125901) (lf 963870381587324982) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 9150449838557864919070) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 6789194527430081380360) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217674763) (lf 3424597) (lf 42334217674763) (lf 42334217674763)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 8855355984270085161004) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 6789149494732342476814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 819742003734659206) (lf 11678277678) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 9298239977124063477814) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028053) (lf 7969885235038023893014) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1466531) (lf 819744752982736926) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 738675561106538518) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 828759093023277104) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349391) (lf 954868679756505152) (lf 26941189349391) (lf 26941189349391)) (node (lf 972891882211819656) (lf 1080958476085461032) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7986798631) (lf 972852292208853000) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1135039058432458864) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 9150539919346505515054) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856700463) (lf 6494001592850987663380) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1261038683465875464) (lf 13691805772) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 136902151184565) (lf 112161863598126) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901705) (lf 8855446067257749012544) (lf 8120901705) (lf 8120901705)) (node (lf 65428660084791) (lf 6789194542823244169252) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 127005875364007) (lf 1134996726899245086) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 123159664394326) (lf 4362543153) (lf 4362543153)) (node (lf 1827031) (lf 936838890701586468) (lf 1827031) (lf 1827031)) (node (lf 16510599358) (lf 9076770958549554233392) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 855780697969082510) (lf 109962102161480) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 130305886871693) (lf 1116998268757737512) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 8707836055084459556872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 136349911810076) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679573217428) (lf 8265060178308352278580) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507057856721) (lf 7674737328758622568468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85837127663780156267462668) (lf 16107724912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 131953475846196) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 8855392030659290234956) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 936838887815807012) (lf 16577781975) (lf 16577781975))) (node (node (lf 31339370061861) (lf 136352529055784) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 7084369465202851627036) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 666607516205088776) (lf 827427) (lf 827427)) (node (lf 3195139) (lf 8560262128882793775160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849709) (lf 131948912164931) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 1117010363385823272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 8855337975369133785142) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 7969786155846221561878) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 864780749122306076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 9150666047623862812768) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 7305703377987562766374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745452171) (lf 1135002774548742190) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7084333437505344225310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 118754638495812) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 1080963977066709046) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852041) (lf 8855355976573503766558) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 8560081958509419560968) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 3408215) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 1135024764781297750) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 8855446056262632734764) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091565) (lf 8707836058382994440206) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851398) (lf 13087703092) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639543) (lf 112161729380396) (lf 8120639543) (lf 8120639543)) (node (lf 6510288983) (lf 8855337980866691924032) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 936831193247776790) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274378863047984037892) (lf 900806791725080606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 138552156323916) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 891797948437413910) (lf 16980353181) (lf 16980353181)) (node (lf 8389566573) (lf 8707691961886615994416) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874766045320) (lf 1008905279020367912) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257831) (lf 1107960283043233800) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 1135043453861691459) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 8855256909476329340980) (lf 51132995510293) (lf 51132995510293)) (node (lf 110620845065368920025317422) (lf 7969786154746709934100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261056277933621256) (lf 14228414548) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 136352328261814) (lf 123156980039726) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622509769) (lf 9298239982621621616704) (lf 123709622509769) (lf 123709622509769)) (node (lf 113038991888536552793096246) (lf 8560081973902582349860) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1035927981061849222) (lf 107214061027368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 131956428636256) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 972878684984377400) (lf 6510338129) (lf 6510338129)) (node (lf 8389599329) (lf 1044936275599589432) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 1117002671837872200) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027697804) (lf 963880277192015912) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052579048063176) (lf 9003074032256896827400) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5704425491) (lf 3277173) (lf 5704425491) (lf 5704425491)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8855392017465150701620) (lf 1761367) (lf 1761367)) (node (lf 132506990739664) (lf 9002983966861419020308) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 103914386137229) (lf 16912769148) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 9298276018015710412876) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999397) (lf 963864884029186092) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 9150449837458353291292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 8559955857719852957704) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 9003074058645175894072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 109960357789828) (lf 3342663) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 138546787237955) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 1135043453861691432) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 8560117989505461846028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087519248530) (lf 3244417) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968320663) (lf 12214255656) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 8855355989767643299894) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 828744799372115990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075613) (lf 85767142006812) (lf 15101075613) (lf 15101075613)) (node (lf 12953559221) (lf 136352327729216) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 698140414741495816) (lf 6510321693) (lf 6510321693)) (node (lf 66527500640313) (lf 9076590809066900946982) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 26941055131685) (lf 900818892459933748) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 8855247890182446678046) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 3277079) (lf 8707800060372300988486) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p25991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c7b28f5f228645128b2c24f22c945a68b1872ca2af063c31c81b2a17f42fc74847f58c7e4212044c7f501111da63b48f6c8ee71bb43b98f6aa287012c88b80770fe6217c43f83cb22863cb48ab91679eda18d488190b907da3b9426f863f210a3d240978eb121aa05bc8b2ce9108e23da28b1c4b507c23d5a8add15b1e5945861db8f3aa2af450c79691571dca456c17981291e91457e2b088a722bb23dc45985c2a2b718fc8acc193037d455e31f819305fe06fa8a1c04b222e01dc3f888af105e1fcc42f887f0796063c31c91431eda440c0d98ee5059618e41e587f310be21fc1f684df023645561d985b90f6d450e31c818f00961e1c88c87f1228622bc165882f036545460d99147a28e20a28a2cf63228a1df47a491511e5a454e31f9140a2a33d8c7af914b227e1df47a4875f05ea45448918f3aa28718ec8a151518efa3d2417a8639031e012c1e581310a4a3ac41f6905d10fa05bc4578e91105e453e11c81b0a29b0f2c0c7863903660fb416584df0eb9451689e91452295450e31c818f07961fb43f988f110be22f443f83ed09be450c3ae514b9ebe3d8c0258f6d226e452643a914791de1fac88c51458f122c428a1c6e90bc619b47b45141a10a44fe0958ee4a27b3d8c89dc1351e9144e60ac803d215544de1e5863509c60fb289ac1311d6144ce89291318ede3daa10fc21f04220d9a897d11f0ebe0bd42808553023617140b887b8a25b43bc7b5512b82220fb2894d04f10ed449e0948ee4a24b002400a84d305720402891c3c5067d44862b6845aa23f1d947b6511d915e20bc46381b50c9a08cc3608284a237010c88cc077222f00bc7ab511585ea3db2889c23b036144462fb87268a1f0f2430984b907c11436286856b0a1d443e25d83e0a21b0b64878510b87f6442632991078c123d5a08ac1150252058c7a483c50301441601680291ce1440e31a84e907d944060b990d48613190402f83f6860f0c1c1ae8308a1ff186c3c68664a1fb186c3c78664809b01340438006a1e3063c87850fb91d2174c39c50f9831e0b540e981b301921952416c18f047206c405c882d21ef239c3fd50f5801a002408b50f380120462878c62d00a606ca877c6ed0f0a1d72876c3d107e143ae2198080a1d301941fa42c98e961d3408d42c585920d5c162504d80d64132873c4fd07e123962f18739117a23c447250e58ac6047e1d687b68237047c00a811aa1c71d3484150e186421cc286fc191007e0692398c32f0656332a395c0cf01f51ace39885e90e551abe35985e70d5d43761aa87b8906f236c41b50db8c56194a86cc6ed0e51435e1d48300a1ab033c08c50d3819e0402045c08b01554346376872ca19f190c0e0509b8746426a427c8ed109d12be25786f4a19b022c06150cb855603ea864c19503e6009285cc04b2171431e16a81b2a18b005c30150c38c7243061e583eaa17f021406248df904613de46b88de81af035c27b84b2a17b42f45ad86f916a142f637d86fd1769207e03b881f11e21fb285dc6510362032606488c0907f23bc41f50b987960fac03b887511de1faa47cc8f9112f23b444b50b78796063c414887503661cd41f650b587920f7a859c8ef10e9067e0c6819ea163084c1b350af8c12105c32950ad8e461eb2855c0cf01f942a62dc80b187661ee2056c0ad001602c2853c59508b91d6e2db875b0f6d42963da82f304b1428e0a1839d021a05a2850c143073e02dc0b5509f8cba1254373470f8e3e1c3c301509d8b66426284dc1f104ea095a84cc3a70f71425e27790958fc62052849c59b0f5d42463d687af0dda187c30140ff84f21b82041c0ff001a0412040c08300120202847c05b0101422e034908aa11b1d143db856b0de920164768804a1170f44282864107f142261d887baa10f1b243138654a10b064c17881bea1070eb43da508189a6153a83fc15b01f541f62dd8186a0f7064c31f81bca0f3189c363865484a3024412880c0a0ef1cfc2e98652a0eb05bc08c801b018541ce0c48593030141c61478302a0df033c08e48d591de23523eec7dd11c141b64578870a0d723c440f4427884e209e31e90668fc3010415e8100829b1f844134093829a024a124c24d04920d9a834c4470ae90fce1e883f2a0cf0f441fa505b87460f1a408d05b1021419623a90638fca205a830c643037d417e06a8116a0bb033c08b505b91f622c282cc0f501de009282bc1f104ad41562ca84d6a0a70f441fc505187a219141fc47f991ce1fe23fec8d70ff9233e47388ce90931bb439347e78fce2122827c8f110d9413632281bea09722c444ec8fb1139223640488b28fcb1f94446483591ee20d23f1c7e31141412643888af1049411e1c0903aa08b211c476880aa08721b447888c2a08309a459a503f8c96066c79f466983e2094a333c6670bca19a281ec195032e0d9a81dc1f1045940e61ac8252a06f09c45c65035872a4092819c863101323dc404484591ee2112818c3d307aa15d2817c4a909dd40b603483f4a0570a3c814c1f1070e0d9a813c1410b16054a3f4c7e9113a13ba651c397072a328a812c28b05b9408e40e80c991de20a2063c0c700260322433c7e710cd20ee46d883a91eb23dc47a502190c2407e47d8810903322e440c501d8b4e16a4612501b828616a41cc81689acb406c6ad847f1ac9406e243848d1aa5) (q (ReplayFast.packedGroup 6 0x8ec35b8f3b0db231ea335cf5f0e02012c31b8605222e01dc3358f2d0efa3cec36c86608cd73db402585d5222e01dc3f9885f10fe440c77287f1115e210431b8605032642143358f48a2833a440978eb102de4352380c7011ebd1df62eb85d10fe222bc41781b104763da2380c04b0c6e445c03b87f30fe2217c457887f105e21043808f2d229a1bb4395cf6b0c263d5a380c193117a064c302866b8cc206f436086d90efa08cc1398f3a8c6f3d9c3078f568bb701dc09a812b0262009c8828f491dca3ac40ac82b90e5507067b281c10bb618648a0875f22e63db485f8f490f261e3c7b18f6b0dd6454c796818f0c6e073479d86d91eae36d41e4802f0a1e12e4380812b10e21e7477288af117e23842f187070cd60a64355822104260f1419c82e705da0d9a8b2c87d115e23a439c51538f26454c7b150bfa2e63db430c81d103c63cb479d81930c7e06fc0de86d90596093c3318e91008a1cf47b4862f0ebe10ac3c68f5f1ed60f2c8b283eb0dd642fc43e51738f0e1e2489e51418bb618648b9863d0cc2199436c842b1e763d8c0f181cd1e92450479651738bb61afc7af87d50c7e45d2858c1231dc91aa635486ad0f4e42c23a1c6350796440c274887d0e86236645788e88fab1afc7b6863500960f2c30c86610d821b647b48f3b03c607347a48f2d210a064c0df81bd1dca0b2c119910309d221f445788d911d21af42ee87428d7f186431d86610db23cec0f181cd1e923cb417991588bb73d9c2ed86bf0ebe1f547b691731e5a07447a487930f1e3d8c7b586eb0f3e3d5c380c02f0972143c38087dd8fba21c28b9c5db0d7e18f48bb8f63026a45ca8bbc63d07a210ac3c983f71e92237627f91268fab18f41e887891e9207447968193037e1d441fc46bf8bb61afc3ea88dd22eb3cb484181cd1e7607448918f48a29721c485fc8af11d21cea46ec5db0d7e1f5431e886a8fab3d8c3ea8f2d03a207347a48f3b02563b9417a91228fab18f40c987d5037d21ae0c99083037d1f56179913c8d7f45ac2edcf671ebe0f2c35f875f0bb6189431f863b1e5a3da47b6818f03a219b47a487930f1e3d8c7b584e30dd623922edc75f0096176c7b181351e921e243c78f6d1ed644dc375879f10ee23c446e91788bb7012c1e587870f263db47a4863503a2078c7968f3b032606f411991651ed20fac33685da8d7f3d7c7b386bf1e923d9c8a58f2d039a3cec8918f6722963cb484182cb222e18e40c7804b079636d417a82e905de3b940918eb1078a0d041588367042239c47ab844d07be21c443588af11de20bc3ea8875036a0fb4119810b000e013485f5169818a3a42108c03d02b2023410880a6a297012c1e581930c7e42140df81bd1dca0bcc1758f6d220621dc478886d2295459e0958f62a2970f2c88b81231d62458c7ab8db507be11242268e71007a056408280fd2056434600d80ae8d7f3d7c02583cb03a2078c7968f3b032618fc0de916504663da4336863107d6176e43e88af11b21b0c35f41c19eca176c0e0916b1ec643443a08f490f123db48a58f2d031e012431b91190fe222bc41781b3025604c41658ee51d6241740b881730f6d452e31e9140a1a318f48688f6d0e823d248a18f2d031e012431b8769a2321fc4457882f03621da431e91498c3219828a1c193228606fa863c637218d43468b58f6322923cb402491190fda23c443681351e9243447ab51498c7a064c3a088bd9e921ae617981be83833d947af81c11e5a1ae439b8f6322961e2489d47698db245dc7b447378096445c3c3879300ee3db47a487f105aa22bc41791568d733d7c88b8639031e012c1e5807721721fb43f987f111e2217c45788bd10fe20bc1f6915703621da47b687370d711da631c818f03620f2c8a441c19eca18fc0e087691e921e4c842913f1ec51da639e863f03261da47af804b222e1e1c3c680771eda3dac3f986350dd6434e42f88eb21a61cea0e0cf650c7e064c0e08f49037e0bcc8a1c2eb0f69070639e81c11ec9434e16581be83833d7c025911700ee1fcc42f887f0fda23c443683cb22ce445c31f819321a607047ab83e122d23dac2608eb10252450c77251698dda1d7427d916187621ee23bec6d922c11dce37691688ed33d7c3b48f490ee63cb488b8639031e012c3be81b10ebe0f2c03b90b90fda1fcc3f588f110be23bc45e887f216e3db48a4c63b229a1ba435cc5e30d723da23bec04b228d1dce02583cb032618fc8428ee5037e0bcc7b6914922051da63af804b222e01dc3f987f10fd6217c45788ef10fe20bc3b48f2d0c7242dc7b6863b0ee645323b4c77d1ec61da48698129025e3b9475891438a0241ba869c2ff224d176e7b28f67228645ac7b191751e5a01243a08f4922321fb447888dd21a6176c3c4878f1eda3dac375879f22f31c0425c8f568bb71fb4478886d0bb5434e3f688f110da1d7c2edc5db1eae0f2401783e107be143c25d90d1096a11347b58eb11eda39c415c82d9007a434c772517784763cea868c3c921a1176e024818f0fda1fc447888af10da20bc0d985db0c6e3db47ab90d1805e0f8428784bb21a23dac15c8eb0a2eb45ac7b1863d0e8245ce8a08f48a2e32024409516f83f20d9a8b6c15f02051d068b5873d826a3d8a2ecc7410bb21cf2868c02f07c2143c25a8f6b0c3643428b5c63d228b0f4421583f4a287) (ReplayFast.packedGroup 6 0x17c3ee43f590ae3d9428783f19eca19ac31e83d100c20fec1f883f51bf90fc641f818f10ae3d94335863d07a201841fd90fd0cca3dac7ab86050c320f2420c8f671ed23d8c319866d21ce3db4375876107e22392816d02d1dc933e61e880690a0a0fda1f8c4df07e120fe7b2866b0c7a0f4403083fb107e3cb242bc66b1eca18f403083fb07a2215c1fac05f07e9215e7a48dfd0cd6215c034912690af19ac03083fb104e3d9241fc06b07e91f561da81808cd719ac6fe80610efb0fec0404767831e20fa39bc5bb076a0622335cf5f00c2100c7ab463580ae42fa2e8c00b0ba1175647d885706a5084e77280bf9e9202e60948dfc80c33d9405c806100d2017c7728dfd017e084c287c79322cd084e02f8dfd00d23b940358f2d0032459c31e842b21fe3dac8738f6d05b21d848418cf8817f017c6fe80690425018605c80431eca3d7c1e5873700c2016c02e80591dca3cb474886390a1e02fc8758f6309ca0fb443e88af105e063c1e2833f05961df40da450f8c721d7c3c987890f1e3d8c7b68f6b09ca44dc37583db85b21f5205fc05d1e5a01647488f3b0472010c02d8ee50c72063c1e58009002643ac7b184e507da21dc43e88f1115e21b441781b505960cf47ab81271d620ae47b5850f0972184c01883db1ce211242ea40619eca02e439b8f5f1bfa18d4796863900c21d7c3c987890f1e3d8c7b68f6b0cd6138c375916480c33d946fe80b90e6e18d47968f5f0c7202fc3b38f3b00c23a4402183c5067e0b2c31c818f0efa06d4418885f215721fc466c1c11ed11df61208f688ecf01847488043039a451c306c18f039a453a05fcdfd1dca04ac7b1873702463ac48928f6b222e18d40368f5f1e5a18e40c783cb00861d9c0e68f3b078a0d0419f82ab059602fc1f6887710fa23c445788cd105e06d4119827d050a07f436086d91ed218347b340bf8e6e0f1419f83411ebe36d42748f6d05de02fa3b3c0770c720f2c3f987f110be22bc43f882f07da04448ab42e9831e0b2c1748331036a08cc13e460d8cda18343cf8684817f1d9c05f824b03020e241b34767a152031a31acdfd00ce3b9431a91668e7b11c485c81c08c6b018c74880671dca1cdc31f8f5f0086005c0048015222e048c75891250e7a1d9c7b583cb05960bcc7b6863522061bac8914767879606ec1198f6908e2070443b887911e2239c43687fb0fea02ec07e808702b239c239ec11109d2043c7b682f31ed242a42388c088e6f1cdc7a4805b1dca43ac3b347379e923d7c6fe873d1e92010c004821300ce3cb40e88737025e3ac431c81d1031e445c1e580770efa1fb43f88f6d11e222bc280886d105e1fd48ab90ab0a9e0b2c0bd811a8feb1cac8b141c18c6211c486040b9838237f47b280b907a218f421783f489bb064c826429f89a6155205cc1c11bfa3d947af80b90ebe0a7c3c987890f1e3d8c7b68f6b0c6a138c37584dd1dca1fd4796805722ca44da26ec63507960154881887d115e23a439f82cb05b2456a14fcf4921a60a7a26cc4d90aca137214fcf5f1e920a7c7b181331d621f7601c807a853f1d7c1e587870f1a3db47b586eb00fe009c01c8f571d62184c14f84c107c21f743834767825a3d8a05ccf5f079607046fe8f6521ee450c77287f51e5a015c31c808108663d8c7ab8079001a009c01c8037222a3ac473883ed097621dc43e887911e222bc473886d11d21fec1f085d30ece43d419f816302de0f147488f3b010e08e405c476785960bd43b38f6ca28702042198f63227b049c85b511589be138c88a811ca24721f445788e90ec21cfa87bcf490102434e21990c79ec604cc85b50bfa2ae18dc16583dd1ed942e605d90f710f142de7589085807201e246cc03700f120fe0d88273107e20a245ec03700f521ae16981b28fab21f446c873e8e57134c39547698a020bd408d47438572134c396474184960d9a35fc2f5067d08461e2821102b206041a0833f07560ac415583668d5f16340b985ce8c6f063c86345d78cda1a1a2eac15901510ba617482ef043d17460b780c287bb140408e4221905623c44368129025e3b9475880cf007a05648b180fc8427449c7a4417582ea030a0e0cf650382175410982211ece42fc45e42218d5e084e2ea86050e823cb40e68f3b042618f43308f570db2183c7b342138d7e17543a08f2d1ebe18dc3ea85f10bea17bc7b481cd1e7607447a486370db23db402491171eae448c3098f6b0bae174c2e88db505961d0c77282e705da08840da882b106223c442f886d10fe0f74860836708e23a441258212844336d411982411d22084c1b38221077e09fa109c213012207ea3b3c7670e7d1d0635f863f10d51afe2ea86bf0c6d17562eb85d10baa1d047b687691e5a1df445ecf490f1e1caa3bec04905aa45423b4c5d50ed2454c7a447698c7e1da47af91450e791da6025863f03261d047b685d50ebe174c2e8911700ee434c3f94741a2e61752380c7450c051abe3068f6b0f1a1e3c89e466b809644da2eac5d70ba218dc33586af0baa19ac8b58f630c7a450c89d45d58ba218dc33585d70baa1abe79680490ed11756335863d032622f43a0866a85fb0be417e836687bb18142ea87a70e521c9c1c384b50d5e11241ee466b8c6e175c2e88f5f009619ac31f863b1e5a3da47b69117217201dc3f887eb115e23bc41790b70362))) (q (q (ReplayFast.packedGroup 6 0x2e42688ee5017e3db46fe804b00c218ac32387f30fe2217c45788c9105e42e40d98f6b05961e44357811b0b6a0ecc3db47659ebe02e42688ee500063cec030864703260bc403381b9049e3da474884710872316a39dc83f1ed91abe21c855289a302fc7b68f5f017237f402583cb00c2440c274887d115e231c85c8f6b0f221d9463b40bf9ebe02fc05c81e7a1521da205fcf5f01723b943c58dfd21fa018205cc0bf1e5a3d246fe804b03ce3d2405f8f2d01723b946fe812f21fe3ac488d80cf0096018431a883110be232487590db0e5644e20f3c18f00c218ac1e587f30fe2217c457887f119220bc1f581e70361133635b8f6883cf3da435b90be817f3d246fe804b00c218ac1e580bf09be0fb443e88af118e079c7b6876d07f3441c86d41e79bfa02fc7a48501224d02fe7a48dfd0096000c79d80611b6a02fc772806703ce3db43b683f910be1fcc0978eb1019e4354880811d07560bdc875803d043e056489c80a709a2133488243f983260184315887f119223ac13990db0372174c165873a83cf018432182ff07e2079c1398f6910fa22bc463907887e3019c0c982ff219d09ce12788cd1d21079e030875f0eee1d743768f6a800737f403081e704e6108c1fc84df0d5e3d7c1f8908711ca3cb4316812b1dca01a42828f6d0ed631940988eb1205a0b2c82e816302de3a44416800300ed40b6316818f036620c442f88c911d641da632c0610c5a079c3f987f110be22bc46490fb0ca52396306913e8fd71de403046af80c2108c0f385db879618ac02583ed10fa21d445788ef118e1fac35785db1ed51abe303877521b50fe60308dfd04e6079c35783f1210e04ac77280690c1a3cb431683f91062217c46481311d6241bc17a8f6d0ed623768578f568c1b064c88a43f980c218b41e881e70c1a23741fc48e38c820f446324767a27637f2357c0611bfa09cc28886471ebe10f41f8806103ce108c62f84e31eda139477282f50a22046c28f851918c21abc62e43f19bfa44ec139cdfd00c2079c7b1827307a20fc43af87670f161e448438f6d1ed61b4c31486070dd6193c46088ef1052238c30688dd11ca0fdc26f84ff0e7e3b9461cc2cb05b2137479648e587f6239246ec6451e5a3da4420c18f22251d9e1398f631bfa3d2446e8f4904e60f446fe806103ce04a40978ee51d6201a406790d5023a0eac0b78e91008a0fe47488f4904ba018431286410c8a0c0c7968f6904b20a3c11c86c918720c8c3b343f19bfa01841f8866b88363d5a306c06100d60194796860d1d210fc61398f631bfa19ac75883f109fe42c21f8cdfd1ec609cc3358eb1025e3d24843802b00c2079c0918ee5108240b47b683f100ed421e024912303263cb21f8c3f10fe540b603486410d7e0bd41e0833d023a43bc06a82c687e3217c46483f098cb01ac1fc48a18ac2215e45088ed115119ae1398f631bfa01840f3866b09fa13fc7b68ee50c52011c41f8c6511ca442a41fc76500c119ae7b1866b1e9209cc6fe806103ce20fc7728069019e047416582f105ea3cb47b6818f0c5a01240d9883110be23241f8855118ca134c3b18f6a87e301840f383f0907f01840f38047107e3cb442b85f10bca19043a18f6d1ed23dac3b1910d0192421a42bc06103ce445c03b80610c5a1fc4457882f10ae40b2891c049008e3cb4772911585e24132306c62d0c1944160478574a1ff1dec030485780ca414a139cf631bfa3d7c139885700961e2c7b68061081e079c3c88f6b217223964728f56a05b183474848579bfa3d240978f631bfa3d7c1398f4902523b943af804b00c2103c31581e71d62215c89c910500ee1fcc42f88c90da6195242bc04b00c2103c0f3872b1eae239486d43f5a2ba2252139cdfd1ebe012c030840f0c560f2c0f382731e5a19ac7a483f509be0fb443e8875115e23bc41788c70fd6455c165833d10ae3b942808f6d21723dac15c8f659eca3ac242bc061081e048c75882b91ed6181c3b790da87eb19ac7a482731e5a3d7c0308dfd081e18ac0f390ff1dca0fd4758802b205a3db442b86d30eca195285cc6070ec6436a42bc04b00c2103c42b502d8096018431581e70ed21afc0b783b51d2208e43698766908301848978c6487eb3d7c6fe80610c8e10e403081e707e919ae6fe806103ce1dec58842739ebe37f40258061081e18ac1e581e7032642e47a4902d09be0fb443e88af108219ac772806705e20cfc0dc83b504663da436482728cd701847af8dfd0096191c0918eb1087219aa35cc6430d7140b685c8f491ebe37f487f902d1dc943fe7af8dfd00c2079c87ec64702463ac421c83f4a1ef44e4875d10500ed42e67af80611bfa103c0f38647087242e2869c6d300c142fe030877b0ca942e6030877b18c940b60258061081e0bc4033811d0236033c758902d0fe605bc42f90ab1d21414610b8366a05b012c030840f03ce3d96015807691cb00bc030885783ce231c45787f100ed20fe03590508ec301843148f5707920fec26987f51ed621c43b188af118e442a335c0611ebe079c1fa911700c23d7c31583cb081e137c1f6887511de1fac0f3807687eb018420783cb0aa212d439584d31eae3dac3b7802f07c2410c86d43f180c218a43b2910a80c319ac03083fb1eca18f41e8902d10ae3d941f887931ec619ac03083fb024e3ac41fa8dfd0a1f) (ReplayFast.packedGroup 6 0x160428eb100c23d7c31583cb1bfa103c04d84df07da21e447387fb00560754796819303d23d240018f3b000a02ee77282f100ce41740dc81630466093c7b48e9108e202f2002cdfd00c200ac0f48f49010a3ac47af862b0796103c04d84df07da21f445788e903aa3cb40018f3b078a0bcc7b6883f000a44947b586eb0e7100160428eb11bfa018401581e91e92075479680031e760f141798f6d107e3d7c31583cb081e026c26f83ed10f6235c3ff887911ce1fec43e88af11d2231c0828e91043e08cc7b48471017602f40028087021a39c40ac8114843f37f4030802b03d23d240ea8f2d00063cec1e282f31eda20fc0c981b905961762082c193049e06e414282cb0d821cfc2e9864c810b37f40308f5f0c560f2c207809b09be0fb443c88e70ff600ac0ea8f2d032607a47a480031e7636d41108ee505e2019c0dc8233049a093c7b48e9108e202f405d8163010a021c1e290f520be39c419c8249043e0e24053409b80c237f47af840f00560754796819303d23d240018f3b01360bc403381b9049e09cc7b48e9110f211c447387fb00063cec0308dfd005607547968067032607a47a482f10372093c74882330236058c05e409b9bfa3b948b380611bfa00ac0ea8f2d0676018c7488009002a3b941108eb11ebe103c31583cb03d23d240018f3b1b6a44947b5860700e60f141798f6d22061d8c43b887d11e222bc43687f7118e1fd4326810101fa041436082ab029e0564124827f1ce207f4043809a85e70bcc3c5833e86773b947af80611bfa103c01581e91e92075479682131eda13a432384391711024604880c4837f064c0df81bd05ca0922082c2b102b60412110c1231bf9084e0c986b8805737f4030866b005502e632090e6808723dc44a402b9bfa010c796804900c2010c796862d00563d8c6fe87eb07e23ac41108ee51eae01841e48609005e42bc46188c711e222bc43687f107c212d487b4043808602e40158f6311ca37f2023c3c90c12443a021c04309be00ac7b18dfd00c2176c7af404380563d8c6fe80610172084c19d80431eda18a402384cd00d218348378f2d0596063c02481b31062217c46488dc899b01840218f6d00563d8c3238f5f087a138c62f40479bfa00ac89a8f6280870cec10980b900063cec6fe8db505ea0fc475880cf20de046c0098009008601a403381711ebe3cb402390eb02b2432c10f80a687e300ac7b181311bf90cee1108ee485d740cc1dc422180563d8c0958dfc842700ac3f58f62817f190c17990ee817300ac3b38f62808f063c030862b07961fcc3f8885f115e21fc464882f07d6195426681b08057000c79d8dfd00c236d405c802b09be13e427e84ff1eda3b9402381291e9202fc61c902d1e5a064c0358645209a06f417282eb049e048c12481771d620efc0ad8180817f018401580b909fa447a015c0b91bfa084c8438213017237f403080bf1dca00ac19d82211eda18a47b2806900c241bc16582f11e5a063c0d9883110be2324329910b0c0e1cac7b587910aa10cee030911f044302fc77281e7042500ae05c80bf1dca01a41098dfd00c21fb43f987f1044223c442f88af1e5a21b4464882f031e18b40d982cb20de3ac4015833b1eda20fc884433b80d241bc75880610c8243bc7b58f570c0e1304084c3c907c102fe030833b1e5a18b405f8f6d221a20c442f88c922121cec05fc33b1e5a37f410980b90f16048c75880bf1eae1904030862d031e0f446da83c90c1200bc32988c3118223c4477886d0fae20a41ef916321e211242a782cb021217242e2875d000e17dc378808520d102fe32080610c5a3d5c1e48609005e02fc32888c111de20a4878876f059644b205fc78b00c218b40c780bf10e222bc45f882f036243c4165875d0dd23da435a85e2817f1e2c030876f1ed60ae405f433b9bfa084c05c83d100063cec6da819300d619141fb904d037a048c17982e504923d5c7588f6d005e056c3b082b1010508863f9885f1192084c05c8061032641341798f571eda3da430486290d8e1942109cdfd1e92084c0218047008a4504772421380c23d241108f6d0eda18a405c8213067619147968f690d8e43e219dc0b900d208847b6833b07a237f41fb812f1d623d5c017876121ed08860018f3b1bfa08840248047008a3cb47728e91049e0fc2110c0b9067637f4030812f02523ac47728069019e04747ab82cb05fe0f24304802f1e5a43ac0c7862d044206ca19dc0b907a2000c79d8dfd00c21fcc19d885f00860124023804511923cb47728e910c8a093c1fb83f11eda18a43b6910a867702e41e880610fe61fc442f88af119220bc19d806909a23db4314876d0c6e442c796864507ed1346030864119f243fc88586271ed10cee3f888af105e1fcc42f88c901720f440308ee521fe0fe4796806b0c8a0cec1fb8f6d0c52442a1fcc18f0c5a21aa19dc8e3017102fe03087730c3e1b2c7b340b99bfa01847af83cb0c56012c05f84df07da21f445788c707f2018405f80b90a02447a05cc061223e3b943af8dfd1ebe012c05c80610c560f2c05f84df07da21f4457882f00063cec27d84d11e5a063c0d982cb02463ac41e2833b057244c2268cee51ebe000c79d8db503260bcc32181bf0376018c1268e9102ee3da42388c49021a2faa05fcf5f017e37f40259118817f1d94796818f1ebe)) (q (ReplayFast.packedGroup 6 0x3a442e88078806f00c48458f6d1e5a018405e81cf1e76074c7a4800301363d5c2168f6307f6016c02790b700c2182431680030062016c6da80370976033c43882cb00f20f1445790f50672231c470817105321934360810b055a3dac3758706819f0184304862d031e00dc43883c5223902f6030800301363d5c2168f6307f63cb4316803100b602f485b40cd819a3d8c013911e819b00c4030877f0ed61dd47a48f6d1ed6141432082f521dd03261578366816b08ac1ac82308063000c018805d016a3d8c06680c90009033600180b51ec600c402e8ee500aa3d7c064c645085a419a05ac0030062017489e8ee480633b9479680311ec6049c7588053000a000c01c805f00f100c600180530061024602f807a809b1914001804780be419a01bc033008d00c6002842d010100ae0e7815c804f10b41e884fd061100160138061042600c47a48061004e00140f3911e800b01847af81bf004e018488f80271dca00dc75881251e92001479d80910ebe0f141a0833f051e0bbc015804d1d2102463af83c5068201841599130809b000c02c8db506ce092c048402b9b6a3b9401b8eb1024a3d240028f3b004e1d7c1e28341067e00ac796818f1eae00cc06680611ebe18ac1e580b510be1f7c418804d05d239c205ad0ab1ebd00ae0138ee5006e3ac4092802a812f058c0c440059dca00dc7588115024a3d2401380610006001479681b9223d00de01387eb1ec6009c87f80031e9200e4030913300f100167af8061039e18ac1e5800510be20c48ab811102b500ae0158f48806343fc013402b800606e439d402780c2009c0018647086a0202013c0030efa000c01b8ee5012e3d5c02d80311d623d7c030808100f20034013878b0f22150c7b68f6b01ae0472013c00300de00dc04b830d0a2204f440088fb114a009c79d83c500623ac47728f57006604540308f5f0c560f2c6da8db71b660cfc35f834105da0b9c7b6810b0d82193446188c111e223bc436887507c20f7c1f683eb097e12dc22084e70ac1009e00180371dca0454013818f00c23d7c31583cb039e436c46088ef105221d40d883ed0472137c0158e90806f00c47588097022a009c0308f5f0c5636d408280cd019e073c79d83c5067e0d04165828f1eae00cc01b864d0d820a141d4810a806f063c0308f5f0c560f2c00188c3118223c447787d7105221d400381b507d608cc05a80611ebe18ac0018079001600dc73880c922d1042e1429029050d033e0c7862b0796436c46088ef105221d489581b28063000c01c80311dca02ee02d80788063000c04b80bb1e763d5c06780591d223d7c0138105022a063c030862b1b6a0f14108833f068239c401880c90c9a1b04142828701bf0ea481540cfa10a000a064c3cb1186230447888ef0fae21d4026810b07d902ee08a8027031e01847af862b0796000c0e790db118223bc414887522ae06c41f682cb0472137c0888e911dca01648374097812e0fec04dc0810005025e03080271e92074c08a85111ebe18ac6db8db3019e026c86d8eb1024a02ec7ab402780c23d7c0df8f2d004e000c75880390097017403c40279e5a01847af862b004e012c43e88af118e018408a864d00c21b1c7b4404b800606e47b6805d00c23d7c31583cb07da440c26f8ee505e20322013c00300ba3d240928ee5010a3d240998f63022a0494772800300ba01847af862b07963db410f824d1e76236404080791eae39c400580270096137c29f83ed044221dc43e831d065623c4457886d0fae23a41f083df0e7e037c2f08007012e021c5958e9116fe09d40b780c0849b04cc7b1811500c23d7c0f290db044223142dd88e711fe0edc36987d2844301847af862b0796436c46188c111e223bc436887507da137c2a784b51eae00cc1f0421f9e9204cc7b181251dca3d7c001821f1e7602047ab85430095087e7a4813300c23d7c31583cb1b6e36cc0f283b70da619547ab88c311822314304803311e223bc473886d10ea23fc1f083df07da0fac25f84b7088216ac2b088a722ba1f4a109c7791ec506fe2008f5683730174109417387560cfa067c1150006018431581d30ca62304477882907f23b9402d80cf0c6904568838060816b02d408a400580c218ac464800482bb063c11d86c92175056e1f6887d115e231c3698650822b0164748410580c218ac1e5878b0f223db47b586eb09d20f6c88140d785961bac303862b079600cc260914b07c10326001811d001a01e205ec033215e410c02340bb80660f2c46188c111e223bc436887507be0f841f683eb097e12dc2d584410ac2215c277409b83a61db431b80c90ca502160c982ff20c1012e001805b00f2003400888d91ce200cc03086090c560f2c6da8119023a0eac0b9816f05ee3a44466887710fa23c4457886d118e0f7c1f0864d0892113425a84c10d823d9c7b5861f0d5217dc339867101ae0d9c2ba87a70b9205742d0402b80b641d2002d0d30ca1000e0308dfd005607a47a480030096421c7af400380c237f401581d51e5a07a47a480050c1a3b948b38dfd00c200ac0f48f4900063cec6da81d51e5a00140358645037e0efc3068ee507a2048c758815b0562020c1a0853d0a920fda002c0611bfa00ac0ea8f2d032607a47a480031e763d7c1e5862b081e026c26f83ed10f2239c3fd80851d6200147b1812b0175) (ReplayFast.packedGroup 6 0xbba166c34f072a0b341dc42df872a09840f683b903720b36166824282bf0b841a482de807b00f40af90d10bb1034606885da885310a445e48959d1e3a540e38dce9123043c0888c0e90ff1d2c32a46178c2e00d443f4889806a185c0cf488580c64332440c019218921fe85a9049033d134630b84d090fb0ccc08d4879807e21e243dc56f0f71209e4138db91b5e071c6c247ef80821fba43cc621044a033a3fcc1271b7d1fbe10e876a813b02743fc87ee903f185c01a881f033d21de2b981470ad2116c0564211842242d243ac14702920602438c7bf162521b60a38149030521ae3a585068fb3039c3ec4869828e05240c2485f8e161eb242dc85b10ba2c6c1318b7c90bb09841348b2890b72c545a0826f1665216619982c2906320c420684031b8d215e2fb86b090ab098458e402b80ae00aa426c3d10875212e03c8438908f1c5c3d648418bde1ac241fc6d70cc520f60a481189067051c0a485cd030520c66e484191b890ede1db8c34905f234483690b4905b15bc414c3610f71209e41381c303b2360a413cdad039a36020b3c10f02cd206e2cb838b21590ade15b80d68d3302640aa468d8d1a1a6430147ed88fe15ec04c81550c561fb2407c61f09a91ffe1c8859f0fae1ebc38587108ff7213c43247f78afe194a3fac0f90e3a13623f9c4ad0a76135a3f8c3d308b51fb62bd87068e231a5c3458602868b1c443908602841b028c0854209841a0d1410447eb8946111a3f3cfed1c9e100c7fe47df87fa105471347db8b321c5c3eb47d98b061bfc0ce88f90fa51f5e1c887ac8fa712a428c84c68e57167c395477f86da09843bf47a787621e963a582598b6e1eda12ac25906be09523bfc1ed04151df62d991608ef316443d74777971a09e459a415b8c86056a3bac6ff054d1dce1c287ae8edf0884152476d8b6e42623b5c621019d18d61cf86b70b5e110405b86348ed309b481f4767873a0434170475b8baa20cc10342478eb6091a3b2c62101ad1d8e3a687b68ec306cc42682da8eb7206441e4743835e090a39fc34f05491cee0f6826304151ce6341858703391cae1c887ae83ff0d3c0ff82a48e0f110422946f18e321eb234dc7550eb21a3e34d868f0c051bbe2d986eb875a1ee235fc38f0d7d1ba614782c28da71f9c44d46cb8b221eb2364c84f10291afe2c886a88d73071c7bd46b5849a226a0b6c5af016e05b2357c2270c420412284c4ad0a1111de22084768d531a7c3d7466ba0c611da32ac64121d918d631a84768ca703840a94651895a1352326c677089d132e26585748c8b0f94279463982220b7231bc221054d055e07481568c6b418c0b646338c7e056a316c60d026d18ae118880c8c53188c06b4615822a15d2306c8091005181e020808487e7187406b406980d20fca178c42f05e1063e31c818e8bc716cc3db42ff89820bfa2f0c03f019d05de89481768bb71bbc05e45d9807a45b22e8c89f09d50f6e14783da80ef17dc2f3872c808b00a40228076857b010415e84be837f114c11881be8b4318cc42042b5856a041229ec29d0a79158603488268a87185c85a453d8c2a0682282c4430ce91406147830489f71b7414344f98b76062a273d0b520861942271c05d11791346019829b0341133644b81c0897f188c08244bb8c3a033a25bc63f0c3a12ce8ac815d020a037c06744af8dba198a01dc03b010911960bd8aee88bf017c217807c888f117c2b3846487f30eac18242178e16180a046c2170ce602321fbc28f057d0fc6321815c87db147c5dd4295852a12ba1f5c1f90c050236046816087c3186c31d83df8f0219821edc3ad06cd0efe0a783538b76060a19dc5910f510c262e0800280b7016c86a40f1837a201a06cc0f101b10bfe309810885ef09045fc41cf80ba01f20e5c1cb1e9a3cac0e78f368423084443742f380be0fca178c05f05cd0bbe2dc806083cb16cc2e74093888a024a0e5c1e51e7e072c79841e583a6079479442ed85da3d841fe8f5885db10442028f5485d3191406642e78c7a0332165c61f0d510ace1d690a4805718b401542ab80b201e214bc7910e8509fe1e5910284e70ed487041538282054a0b2c14302c905ae0a1816a833b1e6c3d2418d831a06720d1c18d034506860c681a082ab05040aa41578282055a0a8c14102a106c6187903482db050c0b64169828605a20b3c14302cd063e0c781b084a321a442a424f90d2206a126c869101d092e45c88b6835722bc0d5423191b62222115c8db110108864768846837723dc0dd41b391ee06ca044c8f70111087e47b8884837b23ec0de421391f6212a108c8e7112107ee45f85e283cf22b42b041c1915215820dfc8ab0ac106f645285608377229c2b041b990ba0d4a0dac85b06a506ce42c8352800f1f6400341ab8fb6001a0d4c5f70d55069e02881c0834b0f44874417780ae430a0b8c5b321b905be2d790a08297018c12840d9829603620b0c19503f505760c981bc82b7064c0dd411587a6111a085c14702c104160c881aa81af06440d340cf832206a2066c3d107ed02f60cb829681370f54259408583220692030c14902ed013e0338084806f190467c4031875a1d6a002c0250be606f2001c0371ebe0014001803100b60144027404d895a141a01bc00300c20334001803100b600dc3068f49009a10b48634037800600c402d8037009f)))) (q (q (ReplayFast.packedGroup 6 0x26433f8698a07f06bc77550398b2e1c3c3d64cc78a4a043c79d88a8997b1bf481f423fa03e084c2ea8165047e0b6a652c7330f65314e0cd8cc684930be41244c4b828e167c65242fd873a41320a5c14b05f9030681c80c10c05088e1c6859f04461caa61fccbd189630fc1878c5285f7166426b411d8f4a047206ac2fb01a9425e1ca81b08017002c00480c28183220400f80c08617065c010801702320c2a845c6a50e2a1eaa843c3a7070a36bc30d86190f5541e63258f4c81ab035437980bca0ef0a2c7b5c39d1ed5055e1ba858502ad41d62cb84d491d30e3447442bd82160af41134c9f98f2066c64f4f658c0e3d9209bc13702d141be3a88118a0d30e14830c3a12059417e145903ea0bb0e1442342238446042a82dc6f70f29415e11a82daa0a3039c3e9504d902a213c63b504983da0dcc0d948a58d42229263bc28b062631da822c3770339217e1c7885ea0870c3c46441b1861e06c281fc3750e12216281cc01d002e030281ac6930d4a22fa819c31305b940be37e87d284430dd4070822102891dd61ba8859208a1dd2152c28b0549176e1c785daa05b0cd41e348478b2e211a384c0e90e111dbe087813a836b1dbc0da50298b3640a2815c3850f5940a635190278e2a1ea210bc59b21261eb434886a3042d2e2607486fd054d1cee38b87a88d331cec5c486989e5b3cb4405501b87320ee201fc1f1207608a401f827e9ef712542234f6da0aa15c485341b18ff606c23bac0e90ee91fee3fd83b890b30dd42c280e902a50a8e1ce88588443202c11082a29ed7044c2d682dd0d9205a2677c27920b532f67b58cbd064233ba7b5c311062e331a384d045054d12fe1168229007e12fa382c01d001e02a22e9c7090ba61c127b4c00901f917860ac85e09ecf0e2c39185970f613d962ca84630ae2136a7b1c395077130ae30e861b05891bd637a8111021a30aa2fbc5f70bde1d7229dc53b095a41527afc389118203dc2f048858d920b6a3a3c257110a094a38dc2bf0c46033a386c28f0e361c343a34f57895a14ec7a4c59509a93cfe2f786aa9a770dfc82d4beb87161bc2462c8c517d634ea106c59d0712083231cc7350c713cee40a8f2d900a04ea2f0c6230bc20afa3b1c3ad0ec5188e15f862305853b960f68e109b8b16b428c8dc49d6320640dc4137902a201409b444388860d9a105cb8904153a5618c83b8840b07b41024e918896063a747c59508b539c61bf8281078d384635b824683bf077c7bd4df3874e0f1a41bce091be6077c70842cf859e1752104c80d106e0822703c5b9206122ae39a84a90c1b16b4455413f8c1a04fa6e7c5851c0d1ae66e78f3f0d72387a6e7cdcf03aa07847944e218b0a0dbc703c0e302a537f61c3859f05d21cac15c82ad20a2042a6e7cdf50392381a6e4c3a304ea0f1a165c3870bb60b2a6e3c011004603f2165c1470b3e0ba4395869304460b2c157810a8c7f18fc330437d86fa409a6e2c4a9115536fe2db91609b7310047204db79c461e7c7104db58cda233c34347ed8b321fb26d9c54f087536be330863b0f6936163cf8e308c5b0df431690269b07084c4034d8182b61ed2401c04310050b8e36482e29af70a2406d82c69aef1d348aa4c77821a0b72460c599118123164628c769a730e2c6324151812a0542687c71905d133e634f872a994b40c48484c779af61f2c6bc4187a152061a632c69d212523ae0cb88ea98b709dc0f883b1069221dc321866898930c5c50c4c3986ba0afa474c0a511d1302e399915497f3090c1a782e297d734dc3de8d38841b03cc106477f8efe2e2641b880c85bf205c80f88191076218416f48ff80ce057247dc727058523e607680f3004923de39382c491e316bc85148ef812a1dfa1b2c36306b20d941f546f59a1e043c605429385261bd2476c2930e1a4232475c2910049091e0b7839f048d23a62ce810a91cf025408548bf8eb222fa43bc25311ce095a221c443088a05822b9c5690ae621dc23043eba07a0fac1b344bb807e12ea472c39711c90196032843a91cf018c8ac48e5872a3292471c8810c06007c06248e18762415a46ec29306cd236e2f485e50eb9235e467882085530e1c15448cd91020312464d0210771231e21f843500be414a154c22905520d9a462c7c10f8a35da460c0f7021522fe3aa860283eb07d428248a78dee152426c48a5871a02941164701849e1c0242cc1130b5a05a23f6c38701ee0294085474f8a9203dc26c47478c061d1c0db83028e8f1d1c3a7860287f30a3c1fc40f58b3203d23ecc3a3114d1cf61bc87ec83ff0dcc0ff405180a21cf23ebc71d10b11a9e2d288a48ca70ddc3ec41678b5a059a0a2c3750ca502260a280888a870de434c442987161a9a0aac37d02a90bfe02f8428831f00d42a1405780ae063a15bc623056d00ce01982fe8e730dec39c427f8c3a041205cc3d10171015602a827e81a30abc0684779870a1de2174c59f0fad01ae03582e88e7f1cfc10246998b121a62175c58905d61a6207ac8790c42041407a810a90b30a3c07b88589173160c071837d02a522de3a3874f0d19047e2d9811e915f163c24b85ce915b043480d48aba12e05a2454c5ad021e05a2453c27920720f1a452c513205d1c06220858103cd1a9e38c87aa82ab162c0aa45db8d4e424a2ecc5bb03110d261d887b485df1d2438042e18766) (q (ReplayFast.packedGroup 6 0x8040099111063a1d345b74c599e8a0ffc7a34c2b9c4a0ffc71347eb9c1a0ffc70544cf810238aa252d111172112266fc83ff1bf50be62018f5884931e7c71e8f5d03ba3f0a009c0130492080430c86590c3a196c3c487810f0e31bc17c866e88b71d2c6a44309883210347dc81dd1ea90be617c879f1c0a38c40e2812d1c2a013c6f842f980ea2e320f1c5710ace1352009c65b01021e1c3c087890cb6187432c8619040209240f1801304ea18ec62e815d01ae0054004838118ba056c17c82c107420c245df845b0306122405287ea8913129462f445b98ba013c03084a30ac615b4615845b09110c260bf80fb09b231645ab4013a13a0c243c087890c3a0b1432c87870cb618641008249177e004c267808109463a3c62fc4891857000c7e981dd1ca1004e3a58bb1094630ac5dc84890a26111c1ec911d02b2004a615d00d202612e47f74489971a12245cd43098f0e1e043c4865b0c3a196430c8201049231a46158c73177e317c0cd84a3061131ce0bf808118b3020c1938ec91fb204c47174c2b8402186432d87890f021e1c26c8c590b1a05fc0be84d5010212c425680fb00120c9c86a8fd9185638ba62cc7870f02196410086190c3a196c5df8c59094a2ca40cd830898df196c0404c698cb209245ab41e38102078a62fcc93193a149c37f90168027004c45e430986123dba62ecc3d1c0638bc0e28e12987b30f40ee81d11e6530f67a781c71f09078e61e81e31f3e07647a741e383c607747a04c3d9c0638bc0eb8db68493080430c861d0cb61e241248c5d187a02043d14c5d8402196c3c08c5d0f8642745c54c5d810201d4623c79f0d86398261ecc3d026a3d3a61ec1dd038e3e140278c2b82563c1a3d1ce031c5e0714709804f025a37ba124c2010c32187432d87890f021e1c12480810cdf13442ea81dd223917563cf8f7289a31e7c7ed43f18f3e3e4a124c2010c3218743c487810c761e1c4168f6f1fb20f640e281d7223a3e3c7d8805d22b20fc41e1824887b33dbc0ee8fd88403427410042cf802a3da2100d117059e0802168c35f078d0b3e3e18b0c84031e1c3c087890cb6187432c8619222e30f463c8c5918e21e1c3c08619222e19643c4865b0c3a30f46318c4722460f6422487330e9a1d2c6268c7504021e7c08880811e46447401b84032009080625485a50afa1e6c30c861d0c0a405c6e68f731fb61e8c2688821119e0b442638893037a0b3c33782010d0d0b4606d829b18563102167c89d0d4e0b4416744d1895213440d08889098e0a2c1008893113a175416886a698b3165426a857109463a3a623c5270a3631c48898c74987b30f462c8c6318f2311c28d874b18e9311e62c8c4718c631e42448c5d0f3e12948084c5d894a403262ccc470cf61f0c630848b0e9631cc24d865518de0f947ff4c4798d61f0c6344c3da236318c62c867b223e317461e874b18bd30f628c8653187a0dfc160828f188e05f408882c91e45447e2c684d50ad6127c2e7511b960a446c1eb852d2245446e88d911f22473fe43cf8ff4a23f448433d848b093e3fba88dd11b0832104488f867b224331c4291858d09aa12b463a511f8102127c728511ba2362c3a88ece570f3e396a88dc67b0916127c80646518b1a194288cc8df0ba5445e3c0861922222c4a88ac58f2242173a889c5950ca144461c287aa8c5f18bc35e43f58af216941fa87d2a21f164c085510d828a45c4454510b870a3192884c63d21d9141634885048cd702dc3354e11816e3842883c5410305035e031907a810b021406b80090bca45623a7c71d0e9d422e1c7908aa20b07e428247d787121f5a3fbc3750fed440e01680028e7f0dcc39f42eb86f20baa880c51f1471431686290c6a1ff1d4428350fd9c6e104c72a430586aa0c12542c51b0a4e2a12002c193000943ee1cc88a880cf019c86a50bba1762b7a009c0130012029a87cd0e721d338dc8748e54a1ef0e2c3d850f586ba0d54160401b803600340554229832208a2460c3891181436e86290da81b312c406c50f188363faa7b3c69f1ecd43ae10d8446a1cf439c7f98403200508a60ca8228a1d3100472150e7881e106c7f150e18af615e469250db9f3638740ee8f3ca1a715ec2bc8b94a1a3187c88886b0a19f186c30e82c0a19b0de413582eaa1970e2c1a287b0a18f3cf47bc81c71c39215e2f4885691f338dc30b8dfe85870e2447582c30582064447c50c5a18a383c0e18dfea18b07640e68f2e8523167422d40d985220362420c5e5108142ee59882a316791c962be857b173d03e607c8078899f159c2b8872509a90fb629a83ec8997133c2654f3196062dc41328b349c033fec805840f1c9920de408816883c3380485d8f310392078441b50bb9c0207a40e988369e6337dc0ea8f2a9c03380479881c503ba20da798cf83038e38b2700cf4d1e62074470050aba1762b9261ad0ab186942de2be857b1a59429680f90a2986b2ccc85290b71869430e2f885e50e4d42fe29a852b185142ee56e826115bd34ce29a852b1a6542e67bc82d31ded42de12f8b0091f70cac18c8afe8c470b0c376862311f542c677b8e1d02463afa6b4c51f0a6a14ac6b450aba1562c541358afaa15f169427550ad863e2d72855c26104ca2be2852c25f163508fe1cf8143047d1cee2cb873aa143026433f82090a8541361aa87b68d33) (ReplayFast.packedGroup 6 0x11c30c80910ebe06c409a8e251bf238f436786cd053a386471a818d104613dc29685d2831b063417fc1fd09f504d62068419026a21fc7dc41b18362106409a8fc0836338bc72f8e031c7612e414e80350ba6237c0d04091812206c47178e3b0f8a0ffc723874d006e311426e8def05a6384a0d8c419026a2f9a048c091081a10643cf8fe70e9643b2048c79f1c7a1d2c1ff86551c91011e01e804f0c3218743c487810f0e06c40238c6f01220bfc20c8c470f450bfe33783d922390926802879f2011011e3c087890cb6187430c81b10f0e134401e8be708320bfc1ff84110c7609240238fcc84931e7c7ea82491f9d0bfe6c287a283630bfc0d8801317010bfe3c387890cb6187401e8c6f10fe0cac17f83091f7a100c7154309861230aa17fcfc91f72106471342f1806a068a124c05f084d08067d084b91f2d06c601e804f0026186432c861d0cb61e243c087870e5610a439d908b20521ea42c881b104e2080412487cf05fe0c8417842ff99ae122c1eb867f1fde13ec7d5424984921f3c66e42498642066c7a7867f0f9e3552100c2010f9e326a100c2010f9e3252100c20106421f3c642420187ae122c24d8fba836306c46418c8b191a322429383d71ff23ef414e8f58836309b40d88cc51a4a2f740e7c19b214106c60d8867f1986349c0cd848f0936000a0d8c1b107ae330c693819b0a4e3dba0d8cff51eb6149c629403d809e004c30c861d0cb61e040e781b11a46314439584290e76422c3d5902917b2330468e8c871a3603a40cd80990cfe3ad401e8e728363073c02786190cb61e040d88c670f5216443e78c6083631e1c3c087890cb6187430c804f039e092419081b10f9e0cec100819b05fe422c3d4859119210cee3c0865b0c32013c0e787cf03620bfc39d87a90b22351217fc74d19f506c63c387810f12196c30e8619009e073c12487cf064206c439d908b0f5216446a28c9105e3066c10041b184e20e541b587330e96352c08881b084931f3c1248cd506763342124c429172108067a98f4509723d2a0e7c04f0026196c3e28b70812309247ad81dd1c75013e0098659009e073c5be874d062e02420f1c3e51c85073e32c8b0e81230cac626404f81221e043c486190f0e196c30e86590026133c1008d1f009e351c22d851909a102463c08789186e0bc2027c7870f021e2430c865b0c3a196400984cf0402134425a804f18c644842998c78809f1e1c0e787f50f021e2430e82c501ee12d430c865b0cb2004c267820109a2036c14c8605009e3f0c7a981e307fe10647e780911c61078e01a837117c60424439874d06fa053467b880903460e54431826b0771013e3c381cf0f021e2430e82c501ee186432d86590026133c10080db0f3e30dc22d8be30e9a33dc0888f070c5a013c61e41cf8cb2004c0e78cc91882140c0f186590cb6073c61b8cd283c7196432d81cf094a334a0e7c7870f021e2432d861d0cb2186400984cf0402073c6318d1f06ee1ccc22d874d19ee0e5408890370361073e3c387810f12196c30e86590c32004c2678201039e13643288c5503c60bfc226850f06220a746788f6f0ea2148c69a450f89a20ffc20c8fcd0a1e38ba226c7890c3a18643c387810cb6196400984cf0f3e080217fcbd1053a1e7c7ad41e3864e078c268844d1f8634a41ff84190b2a3a3c7e78e3105fe118a62ac6510f021e2419082f10ca20c8461bc7870f021e2430c865b0c3a196400984cf0402134431d879f1f820ffc20c8fcd008e38ba328c7870f0212d43c4865b0c3a196430c8013099e080462a874d189a0c3c26887c7224231e2252c7890f020bc20e7c7870f021e2432d861d0cb2186400984cf0402073c62a8c710dfe1d34626830f05e33f0c3c387810f12186432d861d0cb2004c267820109a20ffc20c8c36839f1e1c3c087890cb6187432c86190026133c100863b0ca20bc469886ff094a0c4467887511a6a14547b99017038a0a6c33783f11dbe00e601c81ce894b13441ff84191f9e011c25242f18f0e1e043c486590c32004c32d861d099e0804328832109a20ffc20c8c370f3e3f34717874b05e130de3c087890cb618ec7e780471c6119463288d3106422f9e7e18bd18f3e3f02268c4d11fb111367ef8fdb1f8610441ff8419089a3f547e78e3105fe3a02328c6ff22463f0c28a8321062234d43a88cf0899f1cac214873b21161eac81487a90b22133c69b8d291992323c68f8c551a620f5c0cd85271eb1133e2678c6317c6334c6a38c931a860c84074819b01323abc01e8e6c899f133c5e88c4118e230dc6358c790a4e03a404c83d71da200f474144cf899e0c84281c3170e9a32fa267c4cf072a19445f3850318b2149c66f4be79ea63d1425c8be7193a43346ab46519f7a3d2c328819b193a0f5c64b465199be0f5c66c44cf899e3ef43a6865098b3327c67146519a120f5c67f44cf899e34242938d12899f1d442678c590a06338428d8ce28a07066c64f85271939133e1aa8357006e01ac18042018026196432d87890f021e1c1008d3e894b389425c8e308403353c63e80750656133c29985230a5a35e46b986511ad9004e3c387810f12196c30c82010026129462e8503010201d4715450398ba1e1c3c087890cb618641008013094a444404080750a66148c2968c2b17862ef45da85030b1a135262ec7810c32))) (q (q (ReplayFast.packedGroup 6 0xf4426e850f87fe102c71c424185da078c28184fb09ee000c2f985eb07a2006400883d50dae10a43d49111020a158c244850704821e248ac8c2b0fd630fc0e285271399140e38b850283c70bb41e8853103c62aa407c8a970ae2143c7214571952e0f4401180192152438c4d88a1d0242044c6f383ff1bc9078e1768531155e0f443e08a4314ea1db454b852103c514c61fd85f30bd615c433285150a3614c454e8ac10f8e1db4527457192c615c41d3853309ee000c28a86d7223a1e043da457187a21f1c07c8a3d0a36390c1f28a328a7b158c84c43f186fe37ca001c00307e114561e890e88a1f0f9453a450387aa41d227bc2ed07f613dc25183f089ff166c3d644f787f613da27dca85152e145454440f98b6e03e227bc00308bf128c176c2ed0006117c1ff840d1b0e068a26ece330977105c722445f85da000c1e8845f1b12068a22fc2ed00060f4441881a285db0bb41f881a387a60f540d143f187a20fc471b8e4307fa39321f8c3d107e2102420a8fe287e30f447f584031ff50bb61e888311b1509061e883d521fd068e2e585c70ae9000e00183d1034508f620d8db88347068c71984051c69068e20883ff1c81000e20c8002831b0064008807a82ef0dfc22d413587a20064008849900f210da07cc3d107aa21aa060c80b112e1312002c5b32061000e1e8841f081a3f82000c3d10046004400f86c103fa11240608611000600042eb8f911fee401c201861703b2001413b8fb2800300b40118011003e07f446888d320da05340cf81d900023e247d38277000900061e88449216a100c87380011f5903061e88f711eb23d84336802f0c1e100c417868680070f440168611038e067c4108825119e41b42eb8ff7200e100c85a40018d4207f436e827704f6000c0fa85db110243ac83d80c10c06007c0088001119a3cbc7b88f6f1d26137412089fa81831a840fa888104ee41ec00785db000603e422f8e570182383a07cc6c1089207f435086dd03ea220413b907b026a003c875800301f201f472c8e571bfe38dc7218e0f08d205da07cc6dd086e1a840fa8881001e01e2000c88120f61b74360844907a6004430091151d1e238c000807d0cba1c9c0c680f907e1063652a8aaf0f9a2b02000c3d10dba396472b8e371c86374411e86110001000e35081f50bb6000c0d1818d12c6180a001c06f0d421b740fa90eb00063dc425d860307a210dc1768f6108d2296a25dc6a10dba07d48758f6f04ee220483d8f2f0bb60306060895e831b09dc35081f5110241ec13d86dd0346180c3f891150ac6238c0c683f189763e3a0c6c06f07a210dc0c683f1038e271c3e389d2831b0634332423d8fe2158c1e98e8f00221b0422484dd047a03e225dc3d1201a40548028e9f08d209044f8423d8e4e06363c087b281f31844008818c818319dc0fa88810dba1b042ed81fd0892064400780c109ba184407c818da23a01f41fd9123031e21bc46785d70f3e406207cc6c1089207f433b86dd03ea22040d68135001e064413d85db01f208f4394865d00fa38ac0e290e3031903e6308867703ea220436e81fd08920a6407c865d00fa396471b84bb11ae0bc207cc4490cca1c9c1fd8e8f0ae2415415c80f91c56071447c44dd8cee37fc2ea807d0cba1ca439380f909b903060c8867703ea09dc36e85db0346175406081d11e961e3c11e87270572137682a85711d1d03060c88f71137a090474990a90181068e360844903fa1a8436e81f5110209dc83d81350bb609ec0d18f8f038e27644e287c713a212be2d988ae834700b4440907b03fa184448681c703ba3e447c084bb11a605340d18299047a0fc44af423d8f1e1ca209ac00f0322000c806900f1f1a18442eb88d111a641b40a6823d1c9a440c09a423d80fa0fec0c78fea834f17942f786ac81af08cc11e823b1d32035c7c44051810e0142000c4710c621b0c336868511962344859906d034e00041fd84af1c99134653989ad016e27ca0bbc3fd02ee3a42267c5b3094506163d7872b0b220612084c0350211133610181d7033d12ee36285d6892312a426687d2856b412c2e1404180820ad2034c4ff00d10846225860f04221242252d0231111126e445824d0a85116e19b8cee889b11345e386831735113633f867d173d00061fe844b0c1e430400090b487b31e0486c433b87320dac14583b9047e2182184c0e31e5a373a17fc0b71dc90a761c585910de109261d387b68437043485183131e7506c64e88c49147d06364e189c5061e270209ac1c7033d02463a88116809f086c25d4047914213d201ec65b0102004e02786190f0e02440098ff50d863fda009c7870f12196c30c804f007a024409a804700261b3472684031ff600dc0948f1a808f395c2019005006e04a479140138f0e1e2432d8619009e00f40488135008e004c30e86050f021d7c0d8911d1cb637fc14e80350d9e06840c68e1c83631e1c3c4865b0c32013c01e8091026a011c009861d0c0a1e043af8403005e21fc7b0900904921b3c14e853d1f5a06364108823119e13dc2e9870307ae177417f8688826b3ef4715840310fe3f22048c047007a013c00986190c3a196c3c487810c761d7c0488135031a0ffc184833b036221fc615433b90fe1222184c87f1c9106c601a84b9053a446429e418d8c761e043c486050cb61874009804f007a) (ReplayFast.packedGroup 6 0x103c35644b7896e254227bc5f30bd60f4400c80110cc2212a26ec3790d31129633f873c881f166c35542e585ca29243e48a4e85cb1f3c3e68ab48447000420785b90766088c2bb82e51aee09243d28733099a41742cd8957094a25242d2851f0b8622c444e84dd0222249226ec6a71285133600084b792ae1f0c4b142e5881e16ec0c585b9000204d417244a5891a24da172c2e514921f1c55d42e58f860b92156c37f05590886070828b04423a8c0e18ea0881f00044ab8737121616a42dd892b074e1e944a4851f03061f0c1c18963108e438c6878943124a000c48f42e58f9e2952133c3d104ce1f9c20082e1881e38d214bc78722a9099e1e88fe1047a3ff209fcdcf01c604fa000c001076a057212bc3b104ad088e0a48e0683470ecc3d2416186b237ca0aec5bb020b42a40c440c5a152060a001c0e704350006133892b0b7600044b180ab003e004488580a9126e24141c2893d0b4e0e9c2f98019105a0b9411180c522b245840018254818b24941d383851be6243c41685bb0156007c008910b015224142f98019018a246c0ae81af020a206c19b894312ba371c0c1852901c6455417081a31d7504162fc85eb004600442fe801f020a02f41b381610d3e02d2111c3a7070a16ec05589052216088c8168031053e0a5c48f83d58b8622343fb42e5921e24f42fc85f30bd60f4400c8011003e09ec13c80cf122a031448d815d02c202641b382e5035e2494147891f033639bc73184711ce90b9673c8e6508e239ea000c2e5127a129449b8441074e1e944a485a70b760f4400c801100f2243c000849d12620f9403a8e4080030064008807900020e9c3d289490a3e15244a184a90afa1e6c2e188b1037a05040a1890502f2242a000c00107aa24c2252c93d0b761292259c8110b8512961e880190022129424a84b2894b0e9c3d2894907a2008c00c801100f624c400083e50a9a165448780751b12381c4858119021e379a133c3d10032004423d82671256129449e8483126212ce32e884a894b442c1f8c96305cb1efc4ae42ad866e0f1a133c267126d0a7e19883f084cf11fc49e42238afe15ec4be421d89a6042a0bac0ab12a205d400f85f90bb605842f985eb00320044067828102ba01e410e8223053e41a4330826713ae1f244ea422385d20e440a382ad04450a7e1c88147004617f405e822387760d9a10ec5db05020e446f9417581561cac2cf8391028e17e42f580230bfa1ab410e8175021602341128223053e418405e82cb874e0d9a14fcdf3003217cc2f58023002217f41dd8367017a0b9403c8661121e099e35c891b04ce255a111c72b0722167c0858225028e088c1dd8dfc844730e41e3417581561cac2fc85eb0d5a087400c82e9072205641118175210a0f442508436852f14d428f8a9c82eb17ac01185fd09a60a5c3f0817484470a7c174421d8e560ba41c885f30bd60f4401180190022088c10e83c5077a01e40ae82cb0202211c26986610002078421d89c88157167c1c883d10032004439582e90156042c25286db0db201e421c829e894b0e442528df2853f008c00889310002134c14f8d0f02011296174872b0722167c055810b0bd6006400885fd052e000403c893107a210dc36b884c89131a74395445f8b0a40ba22dc38f0d3e1eaa1efc38f0d510f7642c86b5098d0f5632e884c876f43ec0878f3a848f02dc123435b89021c1a17dc69f0ee50be632e807e85e30e146f942ed874e1e92168c5af028612a438090fa8157004400f910b19f202aa120c3d505f5080e1c8810a8347008c00c82f507b9067e14583150e6a3daa0c6cf431e6a07347024135828e167c8184103851e0cc406bc3a1060100fe01f8135031a040c06b85910be617ac0d183610ade0d6c3d683df0f6d0636016810282eb0b44113410392ae258c3e2909d125503e613a904681af0f4401f843b0032004403c403f800224c2016c59103c9000e00c801f02e9000600083fb031900061fd85f30bd60f4400181031062053407c8663107e1b0436e824105da0bc401681d90002100c7fa8ff70c22080c318866d01ae067c40e88d50d7900060ec86dd0be617ac1e88019002217f400f900505f2080c8ac815d1376037c01f80b500020e3405442ed80060f44081814d07f617ac2f986630dba090441f866501f220c417680190022041406784b308520e1c22d84031f160edc803445b9f123fdc1dbc1cd0476276c4e989bf0f8e116c4e342f987a23f8c7c59005200e012410184a50b410bc607c810307a20be47b0424181f2040c1e88fa708063eb20f1c4031db103e61fd80f908be000a07cc103083210341e8814d1062000c1fd85f30bd6006400886dd1f4a199407c81cd03b23e1c25b8f5481f30bb44e9851b01f2273a0a6d0e7081a108c20c8fe4820713dc00182ed03c6040c0a684dd0dae14dc1e983d51552146c2938a9d1522165c3d7835b0b6e15d20a6c10307f617cc2f586650a29040e0f1879d09ee1b0400185eb0046004428182411c6e145436b86dd0e5610a472b8e1d1cb20414081860f0cda37fc6ee803504061a14469814d05e213341508e2b0f1e396a120c1e30a060f4427b800305da17ac00883d509f6137436b86dd048210a4082878f0f02122461585070ac61ebc3b9838f0a620ffc71d83b71c3114c67238e1b076f080c0eb83b689bb)) (q (ReplayFast.packedGroup 6 0x8d448b40cda1520602054c28b0ee901ee07180e712dd014e02985cd0a96003c00b807b015217d42a080cd0a8e00840808193032206fc4ff811501c625bc17487910f1a07844e041bf8b9a152c007801700f617d42a080cd01ce24b408ac115037e3b5c20a8ecc837f100c2048ece822b37646eb83fd1bb502a60298547127d014e02987db0e560ba41c88147123a16440078021020205ec0bf810b127e249c48386f70b2200b419180e706d6025433b85fb003a11ec2e38459022a15d42538143126624e42c084410b5e114c0df888706a218da029c91d001e008407d80530602240449f837502c606540cb80e9015236540c08385059502a616a81630b22373c2968519100e407c0c083850ef225142d885cf0152078c52b40a9830217ec2f681950322124c24c86ad044e02a41de80272079078e2d7816f2146245c49083350605014e4808021001e03ec48e859106ea19d448385b502fa173c16a892708f60384180893f0b0a373c406823103c624cc029893908821a0c37b84b90c9a1ea2341c62d0535014e0c981911d663aec184813f1cce3b4402981c701320f5c40f41e3927e17d400b8493125a419c296813f03c63b4233ac90702fa0c8c49343a58926173a1b0c4990b9d0c0638b84d885ab003c00e80a70bb61c1214dc515124102a60078195032200740c080a9078a089a096c027207a0ecc0c08671053604b401080270326065400b819706ce0e941d181171326279c0868eed035e2702169c3a720790a6e14d812d0042009c0c98195002e065c1b383b30762045c4b2896b021a3bb40d789688537065401381970042003c33880fb025a03841b381931d72005c1d981171d4a043408882d913521d2c765412d862619c418e89c0804f064c0078017004205240a3867101f60c0408b812d0536264c4b7810d1b3a366c6c782d5025e04cc0718dab1afe3694502802710661e1c2a48d9f1b4236a420389fe8537008400b81490602045c0c98191053636ec6d88d9d1b260b641508dc31b821e0c3fc429b832606441b0829b1b2e0b4c6d643619b220b4c6c7412d8042005c0a48301022e003c0a3867101f6265c4b989fd01c2364c6c7812d021e36548838a1486030d840a48193002e00840cb83008ce3003c010819703220b0415f871d01f90c0e0c980170042065c1d490d7060640f43a8883c8cdf051c1c8903c81d71ff40754301860241bc181466d8cd629443df8a4a8cd71f1c3e68abc8cbf0a2c819465b8e921d14133873a8cb30c3c83b45678d16159c3dc85630ada1ebc1ac86748acf0d541af87af0ace19d2328c3f1210518c63ab85d28c5b0c3c82f461d890211da30bc617171a121c5c24617891e120c5d3444d889a2c7c594867b1659048e0918de91e0204bc75441238246376c0948ec6824704940918e288497092c429461195d611fc57446058a1e38ca301cbbf08fe2e9a300cf2d06f917f608983150e6a0e7481245f98a2e22aa2f9c79b0b0606ea282c1f90a0917ae0b78261119117763a483488baf1d5c3a981a08bab16cc12445d38b6e1eca2e5c3990b933cec0b445b987161eb22d0d01f02dd16562d987b88ae319ac0b743dd8b0a03a41ee42d7821e371204ec2d705a63dfa043cefd05aa3baa022c087013a0112298c38f10be422c3d78693034114563a6811e8a03152c32e879489ef211c1aa87b4899f12a42d284ec809b16c402642c38b5220dc2e1408f8ce2023c08a400180020b0a266c001219512de00088ea88bb000481c4437800240d210bc001042d103e000870c87d700041f5436580020d921f8c001117d0f4e000869a85df000417743d1800222da1a2c0010d1d0b9600087fe84cf0004388424180021a32111c00106890876000905883bf000486441d780021c3a0e5c001212106860008602804b000401241098b6e1d2c3d94035806a413c83581090dfe06820bac4ad0a72135201fc82d06cd004e333863b0026198a008c01106520c8c62b401198760cb4621400d801a43ca002c897110d0006002800112a1001601f85c90b8a0012000c0110001001641480048003088c000401f8b661eca00cc81b0a9d000600082e4802342744a88011099a04d400c801f0186426c0ba8182826b16e484c40238742008a055c33120e1004684e80110189008e1988500802312dc09a859f213a02ac0e5838304ce17e42f985eb07a2008c00c80110f5e1ab422c810b0202343c03c8661099e16dc6d941cb8a62099c84e85150946072c82e85150b320e0c13385f30bd60f4400c80110f5e0ba403c866108b2087421d41cb8a2a166484e89510bf217ac1e986ab08c6056412081cb0a920fc20e5c267213a128a0e4c1cb0392075c0ed81c31f0507260e481c503bd0a461d387b484cf42744a8853104ce00042074267a13a254400085310022007c05383d30522099c2fc85eb0d5610dc27b8266886f0f4400c82e911b210dc3c6843884cf14541338a5d213a25443e4822314bd099e28a909d12a217cc2f5845d04ce088c32f42678ae2099a22ec5310a2a103c00c88bc881f0f4c22e840f088d15c684e89510906123c53c44b78a2a427425b45318bf217ac28a86ad213a12dc28dc53d0ee5145684e800112a1141e20384211c65140e7958f37039a37da0e4cf7503923e7227dc8c921f5139e304803503b6139a207c5f90bd6) (ReplayFast.packedGroup 6 0x3ee486803f0bea17b40cb819105421e4c0df866506c2013418583408067243401f8193032203ec75f8f3d1ef23bdc0e381c51c3a3e6c03e82a107f610bc7da84d91f4e3eb42608a3500660eec3c48fb681f7243401f8193001e005c0c881271d5a3adc0e381c51baa3af41508ec10ee203ec3c482f905bd03ee2fa85ed037e03ec3328a4b0b66126419a85930b9d049e099812685431e3c1904127832200fc0938ee0826700fc150812702663bca1d4c7c714310c862fa85ed0bfe0c821bdc90d007e064c7be81c51f410c860df83610e4d04c609381311bc10b7e0cb8191013a009c2d9904d058d0a860cb819105be1bdc15084bd09b2281451a830b858e0e2419a42df807e17d42f685ff061606fc1b0872705bd0c2e01f878f05bf049c77d4285875a0a1216cc03f014f02a41c080a685ab0e2c39641b1862e06c43e38a2485a706bc0868e86850f266c4db87c713590a16018874d1aee0c2a12dc36b0c6d08be04c877f0a8508868808a3e83c327744bb8099145500fe01f818b832a064c1d8825b002e007485480c2814f20b4169403f814e427401f40a7814e0a1201fc18b014e00fc04ec94d03c21f1c04e41e194a21f3c55b41c3875a40f207dc221148a29443de8a4a814f070c13d80a7075a078419a8926814f00fc11780a701f6257a053c25d007e08bc486817312be245c165837106560ee4430901f014d08be0e1827b124d07860a3838d2079029e053890680ab163402a40018bda003c00b85ff003a1c9c0008426838700fc4af8911122e1e6c1bd818b124e1f1c3e0894d12b205cc28a8907127224840a180b705be05ba0c5c3bd078621ec16941878ce2009a0b9c17b066903ee3e3894c814f05bc49c403f921a029c01f859102e6064c0078017032203ec3d786d900f2078207dc0a701f600fc28681c2807f029c07d803f10d2062414283af207900fe0538195032e061c1de803e830f029c434903d03160622053c173121a003c0c8801d07860e3c1c58391124e0a1c48880a7123a2404190819b1cda026449985c7030d062e1d7827d045e1a7c2fd4173878a062c33782d5038605cc35f833f075209f20b9c2d5031619bc1e2817303110b560c5866f0a1a0f140c483ab1a1e0ce20c5c3c505aa14340c542d5878a249c4ac81c305aa09f43e6877d12990b5616a822e8387256416c8926837f19b40df8a3e8123064c0c885030386024234ac59b0f61056e0ad87b28d1f161c22081e68d1b09dc81d43618b661634332866100ab15141b0403380aa44a401944f78cb613da207c333081d070e12e81c2899f144c2674301873a0c0222fc0e908bd143e206850e847b104c11e426384c60bfa14dc58d0535115e1c08dc881570e840554039886600e21ecc61b07b10d961af8364811f115c04741f58d2a07d2344c39b17f10b361a182cc857b0e3415e45e187121782207c3a9081d1a1e1b590968c730c7c31c4685828e37f2341c39d18ed19d62db90890a0a175a335c5b70bae1eda185c193061508a61c78228809b28d452885ed032617fc0c8854b0866292c39386f9009919364f580b7145d08c61d8836683b3287c1188a0e8387064c0c885030386076470446378732410c15146158f9e1f2c4a6850d12b108a634f82288a13064c0ca8508845f06540c8838f0d3e08ba2fdc72b05a903ee1de80fa8bf3064c0c88e6b1cee071473e45c78d3a125c223450d853a009a284c3b104a512e6018833e884f17b400780210bfe064407e88f687830d543d241758b1a05d21ddca930f822a3219ac3b501990c0e2d490a283c709841dc41498292078a180c1130bf10b663e5895285970e641ca8996853716c429c85ce846b14bc18442318f8a2892110c221157a1f2c55b42218f821f1455842038712443a0f1c3b3207906fe3358aa50f822aaa0c6c3b90f9a2392096c59f040502763e18a44810f04b404e80871de5027616c809d1ee904b67d1809d1df902a61d380a880fb003c00b807c823306bc77640fb832a065c01f407b80f62af450686fd1525035e0c9819121b501ee03d8a050df22822054c82d015240f2026c18d009a3df40e38e228153014c1bf890d078224740c88193032a094c48889170336097c6fa850303a23ca2048ce17038e3dd203dc6fb0dfe2a32029c00f002e01e2026c1d903863852013c195032e013402983c507860ef40134053923a0244007804d02fe014c00b807b061a0eec1e0833500f2240406b89d9139602a44e140d7832606540cb8191104e0d9a03dc021001e03ec00b8079023226044b4807b01ad0466007801700f2038448680d78326064419385031d7a070c75c40918042003c026817f01f605f40298193002e065c0488119123a078c4b289b71352162c09681bf132e0cd406b41bf83260c4c0888221131d04b61e283c3037e04b44cb41e3812205fc4af89451202162c886839d0535009e0138366837f064c0cb80d68123151c2c684ad09ad01360df81a3037e15042d880530bda005c01085ff20e6013439785cf0a2a1d2c08b8795084e1432026c1bf0b6241cc2a08181009a173c25681470b6217ec2fa8017003a419c2498614809b15042d8801700421424048804c837f24744938053019a05ec4af85b30a2a0c8c1bb879b128a241c4908143073222a4087828b1026205480f81b3109e21848b082db0772))))) (q (q (q (ReplayFast.packedGroup 6 0x25544ad851512460ac448485b501610ac61ca818b125e24ec242877d05610b1685485b322c2062c16242cb8caa007a162c92f050a242449d891908fa06fa10ec21d133d0ac649d81bf12310a862918216839305ec0e44287842e2612142c39707322642139c73309d509ae09b85d083c307844b342679212090610b894684532a8410b89b884471f044b0422185d21cac30f868b01fa007a0e4c1c9120508764f781bf14b1085e2d68191212a43ea10ac1630fa908063998f6a837f02dc0df41e18396269a0c5d0a90315076639981110d0d075e37e83dc83970f241e781c683930f241e78941038f161407180c11c41070e09b889f09d9062e0c589088363030445c4193a13a24a20c5c1b1032600b449d818b0efa24620dfc3cb079a16bc832816a8363070c24c849312c206c453487c5213a28b20d8c1c3093211ec4b081b10b5e24ea0d8c1b1037d070e4b081930386071c2c681e4838f1e6c0a183cf079a071c0e48a83130a160c45c8807037a16bc53841c98f36050c1e783cd0b5a043c0e489830b16072c0de81d7151e201c1ce851503b107262d68143079e0f3428c85f30391071e2c981e48387064c2d885cf0b2615dc2b2829b09be25840e181e10b5e25fc5368a7b038e038c297831f021a18020f0c79b02860f3c1e681bd03ce201c12790a3006207664ba88b91425070e2d889610f36064c1e483cf05da1e943a583930a16041c0eb85af146225fc5368e2101c6202c44b87c50992070c53b41d782860f3c1e681e7049e05a20e5c143079e0f342d685250376072644f8190838f29c40188a1083871bdc28041bf8f36050c1e483cf079a161c0de8883089e19ec84e8a4683631f144aa41a18b1e0e920cbc3cf0796044c27688a3049e0a8a0cac735073a044c30641938a8a14fc2a58511032a010c0c985ad0322228c1278595072622a20c9c51107920f3c5418a9b03262a8437c85830985064e0c985810b0a29944c2839102fe28ec63287cb1531065629f81950b5e16b45384195913e204c288819121461bbc50b41938a220f241e784c3098a1bdc07182e9130906461e783cb021e13b20c5c5af016e0f2c1e6847b08ea223c127816e830f230407b83891ebe085415f417596fe1efc5c0417396f62f0c3e08bc0829305146c1865e826f0f341e781ba8267197424a843e824f049c07080e717c1049e5ea80e3199d048630581db0c9d000600084f6823f0004335411d800219d208bc0010ca103f600085d681f7000429840d78002196a065c001099902be000845c8153000462540a7800210da04ec001042d0246000840e810f00041f8407f80020f4a03ec00105dd01ee00083d080b700041a2405380020b92026c00104cd00fe000824080670004111402780020872012c00103ad008600081ca803b00040d0401780020092007c19b0e7d000600b80010c2a003c4a9401785b2249a007c053007e000411480a9121a064c0c88827124e003c19586b901220074286865d0f2625344968533002d00760ca8341067e0e2c1ed4017921a00fc0c98191218d003e01f80a9121a249c1358910800300fc053818b000224344938265122d00060078001002e12e2000c001002f04240074001807e064c48681910392003c01981bf064205d4000400f804200cc007834105620cfc41681c2801f0084186804d001e009c199801713522a7c5378a1514720dc42d7839d07724084851401780420134007802710fa00cc199830d01b6005c19a82cb01ee00741b883b910c2219480f880521f6265c4d281110a3204ea00ec9b7152614641db4017921a00fc0c98191145e266c50785af073a044c7708eeb038e04da007c017121a00fc0c9800f0322007403c86b8803b02740268033121a00fc0c980170322007432e87dd050e1424065889509a2016c3e3864c80b727dc05b8a7c804317d400b9053009a00cc486803f032606440e480d700b602bc010809d050a197407d807a8043243401f85f50bda064c00b8021032201f4331854b0a2a04840ec90b9062e28e42728ee1038a3baa03ec90d0cba0cac03dca29145e0f9451c405b807e064c4868191039200cc2fa85ed010e00fc0268033121a024402d8ef30bea005c82980d700f601f42a58f9b09ca00fc0c9890d03220724048807d0a963e6c21885b30f66173c3c0858d04022a0203dc90d007e02440c981910392003c00b82f901390136019890d007e064c0c8804d039202bc03d809d07660a5c3d2865d00fd03ee0d8890c81af243401f819303223ce47bb81c51f3101fe486803f001e005c03f809101ae0cac110407b809a00cc05780fb0b6a009c007802102f605cc0c380fd070e151c457807a81f7243401f800f002e145403c81d9063a0242057c03f032624340c881c90bea17b4043c1bf06c20006007802100020402026c033001e00840a482b120fd00ce00b802100660134142808706aa0472043c285002e00840a4811680f7243401f800f003a02bc0f085f8809b00cc486803f0bea17b40c98191037e01340e4808706420d8403d837b1e85021e486803f032606440e483210589013619f82f5023d00ce486803f0326064401980530d7100ce01f8193032200cc07d804d0f1a1e1c1628307010e009c50783a91449013607d890d007e17d42f68191037e1994190836108660b1402682730121) (q (ReplayFast.packedGroup 6 0x15fc1e783cb056a42ba023c0470481035e17681a3133900060e582410002011e2d285a90b4e0be44ce82ed1355000602381e1039642a40f38197069a1e6c0e584df05da0b1400080d7146d065e3af81cb03c2011c85481e70f361f4447e88d50482085c4a38197133a26e482e819104ce269c0748994832f09042ef81970546062c2e0881703261f94317826a842f09045188a71134629fc0cb905d05dd079e05882410afe05041e783cd03ce093c10b82ed0f4a267451883b105bd085e0588141048215fc1e683cf03ce093c4a382a31211011e0f081cb016209042bf8141079e0f2c1e68a4705da2a642d282170e66044402384f51572227c82e880903762a2c1a38dce831709042d283cf0796062a10bc1cb0522291a0f0d0e31245072e0e5839507320784854899883c335dc3a683490509072e12087cf0f8e072a06bc7a507620d540d1874b016209042bf819118ca078407488590a221704293880b043a225c32e905b01ad07861208a03132a27a4500847f037d06465f584290ac61a5c345807d0f6503a612080b110b203a440588970321072e12081090396078410b8aa10632147c5138d770451085e05882410afe05041e783cb03c22a8428f85a5045245546bb8733144e42bc0e1811111460d4412882dc83c3090405883cf0796000440d8a99140e147c10b87f713660a1c40341cb848202c40a782a1039642a40f040f1816205041e783cd01e10d862cb87a9068b1a8c190c691022d093606b889b049a2162158c28b062a32f2023c0b10b161e6c0a083cf07960f3402340d781620f241e780e9099102c605880d7129d062e08982a3212a13d206bc18b01ae144429585350a3e260c4c58985095a0bb44bc82b10f8e2632158c5970e2e13520c5c0d703160ac2177ca710a2629b2158c0b105620b3485482ef03110ac63b681c181620412051c09f0146005a0c5c1c101ae062c3ed82b08617239c22842b18a3e0ac20c5c0d7038214d428f8abf03162a6a177c52b0a3e0bb454141c181ae0bbc29a851f061626d44d582ed0e960702185c17901ae14d418587c714990c2e0bc80d70a3e0ecc3d287c714750be61d987a514e10bbe0b187bf016206244ad851f05da251a16fc16f13d90b361668a9b0a522a0a166c51d0a262a3a150c9470a262502133c9ab0a26269a0c8c3c9079e15e4262418d81ee136a09bc8030275035e13380d701620b3409b82a1155a2a54058876d14822a9c0c687cb15450636058876d148216dc1c883c9079e319467c82d922c206444f082e900622a1c4fa836d0dee286c13084c30636226c433818c8543035c13382cd026e0a8416f8abf0eda16dc52687cf15661cac345869705cb03f43d942df8542035c13382cd026e0b7c4b0818b8eda0b640c542df81ae099c166813712c20a842db87cd04ce0f241e782e90eda42a437b8a37133a45842bc84c313da224c80f816f14610b6639582e90d1618c401242a181ae251a09bc137153602c43df8a94826f090415085a90f3615f40a1813710261efc01890a314450a8612082a10f7e29340bc89b4859b035c0848946858b2a841768a528563042455042a181621f1c4a7426b87960f342d3847284cf035c0588987130a25fc13389790f8e1f3c3e6898d1312262c2db91610e961e944b6915506aa259c632897b08fe064a133c0d70eda26120e0c7c722aa26720c8c0b103222a1c2c08a66832315e42bd8a628317099c3e787cd1565035e06b810f031606440e089788323035c087818b12ce04444ba82411aee1f344c5418b8322090406b818b021e09aa143c89d181642ba0c5c10f0541035e12081910316035c14382a182f22422143c191050e090214dc2cd05b90a1e0c580d704d709ac1c889290f9a42a44d38847136909ae4b087c71251035e0c58983038225e43e3898d12ce1f3c3e691551312035c4c541c1826a259a0c5c3cb079e169427688a3049e050c10b8169069a062c2bd857d0382260c4bc897b131a442c82e89890f92262a0e0c9410382294c5168391108e3194133ca4d0f92291a111c487146107061c1893512c2319482e89550f92256a0c8c19112060704111890904821f1c0bc8928848302c44a74223a15226e20e4c1af02bd07060e085790b4a0f241e782e921521bdc26180431166170c4d1848708fe26cc24489a0838302c485489ae832302c41e783cd028616b4087819111461f8c1278169069a07042bc894e800b0f241e783cd0009070e1e783cb04d500162c08451000a13120c9c39f037d03c61be858b01e102c6058819283170f3c1e581c28163062c49780b10a6e072414389548393072416284af126907260e4822302f624ec05883cf079614e4481894706de0cb42d591550efa1ccc48c84eb072e228c43383b90f8209844b086bf122507260e48223844602c416289a104821f044dc817118c9090611180b10f9626ca111c0b104ce088c10a897f0f8229fc395869d0f9629da111c267016216bc10a853704461f2c4aa42238482125c14d8941044631941c8838b12e2039c10d803112e9088e11180b0850f1f2c0584215829e0852133c2c51269072e10b8a8303960a1a058c0b10a22099c4ad85470391099e05882670a82256a133c0b10a22099a058c0b105420b142da88af12690a8605882c5031624bc49a8909115e16c415089468163) (ReplayFast.packedGroup 6 0xea62dd83a5834606221bec37d0f921f0c6a0437d9a7a1efc69f437b99da33a41eb8ce686a3116c2b386310065032e2cd80ca859b2d2c2418b4e83bf42f41668bb2802f077c0508016868f0d1c243847f17350d1e5d3848d17250bf62d485a715d50be6599816f16e908c60f8823085df0cb485642e18f8e357216fc5a918350b6e18c8d1885a72e5423f8ba0859b2f2437f8b58858b1f0457b41df83be005a15ec08100d90ad62228026854301b4319843885371be426342878fce08f41708fe0850b179439741df83be024a140c5350a563582135cad50f922b5a133c1af05b509461288bc90f922f1a128c7c30f7e2f12080caf50f922bca00ac01518661f2461840158f861efc6174009802a0024080424d8e6603a2114c59f205609d40f882288037167c00d4241850241a2114c59f057908761c788468437329400340d18ace45842b183490e921d1405e804d204d02f603e8348803708641d88391028e343c10d82e90e561c2c38a81a707d6438c06880bd003604b210dc3910bba027210cc5dd01f5029e25880a6841f039c09d41fb8d4a1a4c00e41e78d6e18720d4c5e9035107860d581c2839706bc10b868881d7083c10c8366800f0e6418c810d02ca205c40a901f1076213c430829a800303ac0008006838700040fd41ab800206aa078c27b01e1070613d8df2837f163c249854b03c9064e21a8641118d04ce2a48132831709ec1564171a2e21fda0adc5af1ac505063e187bf1ae1047e08682c281e31a8484f40b18db61caa033c02300ce02aa057c0b10efa2cf40578b25023e03c45bc411f823e2eec05887c10f962ef435f8bb8815f047c5dd80b102822b440bf8b79072e0db413090a915de1bbc5b3831b015d050605880f116f205c4058811f17761f045de85910f962ee463287af172e19dc117411f816214545b380f116f20e5408f818b167a056c12e814103262ef41b88b0b17460c5c1dc8861203e05bc23241418282056a0d9c749003d065e40988150366213c82b419383162cf4058811f0b2642a41ef85db15de2ee45cb8ba301af16bc06b415b81e22de405885b322c22cf40ad82651615056e08f80b10a2a2d9c0bd8aef021a046c2d99161167a2c2c0ad903e83171df405840af815e0ee20a0c0f1016216cc8b0827c823f0334078d09d016302c406240d78d6e02dc0b790630c3902c606b8bbd176e0ba4395861f01622c9467c869317721f3c3e48b79177603be1d3807d0f6902c606b8bbd0e560ba430f90a915de2edc0588b7907321f343e7836d17762ee468790e30d162d4c5b3807d061e0d245d185eb167902c65db80d7177a42a457785a90e560ba430f8ba301de2eec3e48bb922161a2c5cb80f1022e02c2078c47f0af6407c45883ed0b8503be06b8bbd176e42a457785a90722211c6878bad16a614ac073821b21c62d9a06bd0a9176e1f1c5bc87bf17761f0c5dc8ba30b4e060c5d183a7070605e45778b0b01de2cf4063839f016e035c592827b20c22d9c08d8d8105a503be0bc8aef02ee0d248718b530e662d9c074c2fd2145035e0b780b703da097c40b883b0486438c0d78b66815f02bc43040b1a1462d9a057d01f02de2e8a02dc1f1076209dc1a486690e8e1bcc321805b0d19029e0779054800b16dc2cb90dd0f5d000600281c10002090405380af074e04d4148811f022e1ccc05887c913662a640c58a20816326d454d818b144502be05781c100020904058910b2132158c17d87730cee035c5358a7b0e7a279206bc1c10522029c05783852132158c01086410c761dcc33b82fb0e66168c00283a7023e442c05882410afe05041e580e90a3a070c06b8dcb08f61dec37283c51b7903a612080b113be299439e8a7081af090428e8196814f02bc0e08001048202c406b90990522158c2db85f70ee6029c33b869101d21f245358a7b094a2792074c241016229a453b873d13c5035e2b380af83960902002c241000a14d412080050b82179c2f281c1000202c42bf83c9079a035c1c280af151e03a488886770d4a1a8c4f281e714d503a605882410afe1bdc019824d1415035e12080050b7a14440e08001157e1e6c07880db213215ac2b185b709ae0b32002c001016209042bf8141079e0f3406b8005037e169c0748abf0f36457a074c241037e169c058857f079e0f2c3df90a91372064c2e189f911620d248b0889d0e6616dc8578aa0800b00140e086970a3500162f385e5038200040f08385015e08745478005222200cc0748a0a800b179c0f085e503820e140578001043a2a3c06b80b10d4a1a8c4f28a6b0132038c002421d83c2070410e82238a7a40aa10ec5e703c217940e08385015e09043e48a8b006603a450341e1848207843df87c9157107860008241157e1f0c55940d781ae24ea0dfca7f000209043df8a7a81af0904243847f037e035c0e5c1cb0f7e25820e5c00112b5035e2f385e5038202c41e783852216035c05786f70066298c1ee8a00837f07040008241156629a43df8ab9070a166c35187ae81af1a5c88840478b2e00943d440018396000402382ed0f4a035c1c983b103c227b40df8a30808f251c0e5800104821f0c0e0804712c24174150404783820904023848d090e29fc82e8a6114da166c0748beb1405011e0e08047032e085e399829083cf126c22741e1844609020cbc0b10482))) (q (q (ReplayFast.packedGroup 6 0xb0c46d85f7116222d41ce86b1113a201407f86a708da18ec06d8b6521de136a090c3a709f2048421390e3066e046c6c0811995c62b7c08c8ada824313e41d3857b0a06438c19b811b1b02142423f8b6316720464583403586a60e0c0a385bb023e02bc28f83a70a0213d48b0834904f2016c677856b0ac600d421383f521c60b243a287490f121e2c43b86770eca0d9477b8f211dce203c0ed8be917e2194c5f6403586a60e0c677814700b609e41a485010b76047c057851f0d8215ec159875f07ea438c16487850f121e2c3b28f270dca3bdc7908f251dce11ec24e862703b6048478882c307f6230c1ce803516dd0ace13c851f0b4a15ec1e985c31162407c0b380b305660cf227ac501023e02bc28f85a50af6142c21390e309ea22c41098ae315c22b7c56d828b04cd142e280811f015e15ec28190e30a1211fc5a78b0716c62ce414582a30d92099a284c51f0b4a170c16188b1073e407c85d45038a3e15ec1e982c3073e10c2280c11f015e13e6087811109ee438c57144f7821e109a27ac6110b850f4e23f83d28033064400c44eb822213960d78ef089af04440878c04840b097c102416184ae0acc0b04119863a046226ac1110e6a197a268c6ff20a113361348bc6899317dc1a444c7a1c6316a261c1111e35016e02d8230898304440878ae2897b0ba4390872b028e0dfc1ed8673022d12c6395859f2056187c0778052841f044410742678736099a252c6fd20a11216407836484cf0c74133421b81ce086a1fac27907e911b628f876e85bf169c16f4465890a34b222bcc1f0f923082228c597101e0012107c313041d0fd637180ff0cba127208fcdbf023d0f7e2cf872b034e0a02008c011064e1cc21c6c5a9071909b6458901f21462daa0e7c26d039d0f563e48d4e823f1db408f43d397561efc5d443cf95b21efc56b43cd96561efc59643c9821a0c7c2e443c18782357c3e48d5c87831f0c3df8d5a8417150c04c820a871b14ac001437d863a07221a8c6570dc90b863e782e080830e3402040458f361a3a014c0290089006e068801a81df17bc077418786c6061a19dc37d11890b6e0ba80ae85b309d469d4293861e0cea10dc51f07e900d6309803481530e44054411f823e0b643e6821b0212354a10dc10905b21f3408f82db184232cc2db8031016e340410d826518d909162b38292823f0b6408f847f06a2042408f847f05b60b642df85c10f9a35946128cb50062341418c810d115a172c40980db101220d41228be519f21cac0968c990cee23ba122c36f061203842a182451ac10a4e1c58281006615943d58697009a03f414942db83460b6c16c87cd17390d463e38baa85b7068c08f847f05b21f345d4424599323d9c66d4243848a11b412142d988a2047a140c38b00661eb208fc11f05021f343e382d9021232ea16cc10900620a043e787cd023e42a45fd8cb31972329c1cc857b021a32d4161852b196e165c00282d907be19dc5e9873d19010a0608f90a919522fdc140810907950a062bd803119420e7408682c30a5614d46558caf02e30f04423411fa152047c0b887c715ee042401885b70f8e1f346af8d1905b6359c2d490a3102a213c40b87e5021a02dc3d9821b07a61ccc22e41718f9e1f3408481710502001440d83510d2e0f321a8c5a9006216dc68a8ce5194a03a2140c171006216dc1cb8351079214ac1408d591a1605bc05b87b30632043440b881504361ccc3f2884f08ae057a1e4c5a90586170c08688b10b4234120b8c109185e30842bd901d02e242fc2cb82d9000a0f7c5e78677045e2fca0b8c031181e0c642e1817118520b6440d8bcf07aa30020b8c397116622ec40488671c422f3c67c8bf306da078a08fc109023e42dc85483cf073e00c427c8171021a0b0c29985351a6634842cc85a9006205c48518815109e16dc3d987330d060f2407b87f282e333d43df8cf2823f042401884bd073e047c2328d2b19d214d408684b10585047e01884bd073e42a42bd817105d21cac30f84a5079a34f45b58535023d12963e480d71a5d05c601885a9094a14d46998cf317be206c8518171199512962bd8031073e16a416185c3021a22c480f84a4897b42a40848c170f92305483e84b985d21cac30f83cc896315fc87082d917b51296602816f19d5126e3e687cf197111de23b8cae890b1f0c69444778f9232b2239c38b0e421eaa232cd290f9234aa22ec23b02bd115e11d83d288a32dcc23f8b74888b10bc05b87bf175510de5b687bf16dd10c65a187bf168910be5a180b7175110a64388b10884f2bd43df8af6881f14ac08f4285850a1e5a0bac76d02e90fc6869905d0e49010647480a500810f7668b87bf1a290f4e2d3847687a335343e18d5085530e0415483c687770eec3df87c91ad90eee6b787c31ad50ea61d487c90f7e31f21d4cc7b0f8631fa1a8c57b0af2356207cc27503e20e0435780f8845b158c2b68462844f0e040f8827508ae01061138041045a1884113417587760ea401881750d3e116c67c80050dee0d441e88b7f15922d745bb82b185622d221e8c7cd17662db456b862d16b105d60ba87cd0f8e2f221e7cc170f7e30621e6c56701fa174a1e5ccb10f7e32ba1e4cccb0f7e33321dec423082e38d21ddc10907762df43e48b7e87771f343e78bc4875f035c5ba437d86fa1f343e787c71af9) (ReplayFast.packedGroup 6 0x116c3e48ba884871284121847f084d090e25084df0b76046c24d8015074e3604256854f0aa6123424a82430f7e22446078bef17e60c740d7825f1dda0f1477542439822309c2438bf117ea0e6c0888851035e07b412f883b04863bba256c51f095a1efc60884eb17e112b64488c0f09ca2fba24dc49b094300ac22bc03508ad126e885810086bf044444887c916d5062e13d818b06be22940c140eb857e03ac38d408d807e023446e448d8fda060a243cc1118662fc4088873506f911fe2cd877307d20a42239c473015d11de2d4816f090612ca239c76d02b911960f6825f0e85103e2bc840e88c702dc5d5445f816e2dd222dc0b7174d114e1318ba0889f2c6c1318b7487972bcc2438aea869b119c26741d583aa2cba0ddc4a9021e14ac2bc85a90286121c2e182c3116222cc1a6901f113a06ec227816683e7442c00c41d583e6057485483cb15be114c2be833706fe0e9c17690e31be6046c6c080af0a3e043c59886c106060e7440a82c3100a2ce457d8483063a1ddc776813d0cba075478243cb879607ca229c3cb0f862d021e5c237168907ce0f983cb0032442c21843cb96821f245a141f383e6126c23b41f3805634e41e587cd03e5114619b8e70889f11bc26741f38f8e32ea049c1f3012508e62438baa846f1c6417482f682cb050c086819702ca08e411b876088170e6427d43f5807e111a0b6c39f02d90f661ec90d90c3e1b821b0c76507e61b820f4d0df06c1074e14581af0546044c4424131877a04c20e8c3f503a2074c0f48e1283a33e540e88e5c877b102c1de82d28817104420e841f1c710fd67ee8e2f03aa3e12159ce4f1c02102c7204131a1fa3932095d0b102623a8c0958dd484ab0d24122864304a9082e15c812c808f1a742b38c65008e0d543da863b0dbd07861bc820a804b159c0f0802481c3038409d82b30495069e0d3914887e30cc414790cf0cc218fc31d80aa86eb148432242b385662002171c11305c60a8a11ac10d063e08d21a2c55909d904761a2811c86c31d94231403387621c84019415b88be1b4c1ba411da20a0d8438f8116810f021c351811c810f166c87b8721023900ce04390710a0a06dc019409d8b5a056a043c505010d00761d8902907e202741ab83f50a0a00721fac70b21190fc62f780bc87d31a44351808681971a8c06543098a320c2214ac8610aba4292122c567069245842b18020804b159c02380250d2e0a5402641e38c6209120b0c56703c643943ac816086eb0dd45c4415786ea055c37e870887a7055c35a845e83cf02dc0f343c185123daa10cc2190ac645821c0c4ad08a10d6e13782ea852b021c14a41d78952145c0eb429b89520a6a1a3c3490e9221da18bc3e51de90b861cb826505c10bee127804485c30c5c1dc40f9a1361d1c07c405b8702016a154c1f1074609ec1c082fb0d3e116c2b482a9097d0b7e2c4867f0132150c315835a81f3002c07c42d39fda402c20c8e4e859343e40a68604839700ac17b8035023e0f4c16482e1078205e40e58303203e22c42d480af068e147c1f885c28397307c3e18c228057057400cc2f7006a047c2dd8179015e147c16985670b3e12c4090811b04da0b7c00c82811e220a4479286430c8218ec7788f171e421004304802b1dee09e40e542df95d22d845ce819f16990b4e01a82f702f2047c05783a707a60b7c1698177055a09740e5c03515d20fa401a826d0546205c40a883b109e2e4c5828b37016e072a1f4c03516c10b7e5a682df16c22ba41f3c21701d10f4e01a90e305a50b86170846486db0c6413287fb06f90d9e41c884f06f90d961ce85c885ef42a41a942d3973a1efc5cf42c999fe1f0c681424b84960512159c5590fd109b6088810f180d078e2b3828103c3179408b41618eaa021c026847281ab0f9c1f481e0816709e40b0405186da0e5c0f14035a15200d41a9826d0bb2047c057851f068e16ec25082e900a22bcc14880b321c60b243c184c315c502ce3e48af480a3047c057851f0af642642d183470b8622d440288b3043e22c444e901f0b7612841d3872b05d2187c33b8391028e043c161839f02ce02cc356867306ce0a4439984ef09e6157c229844f012a04b406d82af0272035420180511e3d02ce057851f2132168c2e188b1203e059c059810f0e560ba430f86932136045c284426d806a09b415987c315ed0ace579826d8af6047c136848d0f8602bc28f810f05860e7415990e316dd0ace3e187c9179109b62dd8603023e02bc28f85a90af6170c13690e304a1072618e8815109e0722125c0e11e5900d6854803483832d6c3df8b5881870e040e040358b7606241d3811f0b760d4c1c1803519f2159c2cf82e90962092c1a48279004218ec32086430dca094c12a849d03ee002c04580c3025a0164840843a84970d4c2cf85670b76047c057851f018e0acc1258019097a0a0408d8ae302220a447928e8d0c82190c78b8ef108e20bda125c2b306a612c408f80af0af60484571851f0b4a2bd45708adf0c220a2c1cd85c3049618e2159c3530962047c057857b021e0acc40d84bd0a1211fc1698ba906022d8a159c10f096215ec090850908fe2d3c0edcba9033e2d8a090c72b0d2e159c08b403586a60e0c0a3811f015e147c2d2857b006a04848b0834902ee09e402d8cef0ad6158c39983d309ee109c14f830d0b86)) (q (ReplayFast.packedGroup 6 0x22e14c812b16de2c6405d8019021e0c9c0cd8b651d16022c74240ff95ee2b8c56f8adb15ba0ddc0d781111b320532049c11b018e02bc07f818d0326063c57f8019071a024c5844193815e2d1459880290032024c59d418f815e05bc095881316de010c00c80bb01262d920c6cb3916c604ac58340ff8236031c2dd8ae315be2b6c00c81110a3e06bc07880930a9a3bc205ac28b073a0b8a049c09301e223a401390ed057900fe3c480ff007e072a03fc349076209dc0f888e100fe1d1c00586e104fe02d20c5d0ed0caa17c4142415b9666117c572415786d63d8a07ec6a30d2203f20a6c25f033607b43cd839b05160c443ad879f036905061ab83048273079c831816c82570c4408fc39f03a501b6871806d03f20d1a046c2a30226050c1b5825b061e0a2c046411983da091c23482730f6903be2d2848307ca0d1416140eb8b560dd2067c5830535032e2d7857081930e6c23240bd8a220ef205dc58309a102861c28cee813b16a404e409f8bca03ba049c0a1012500d62248034811b0e6c0cb408b856e1d9486f8f6480f30a2c75882a280db1b9437186190179015e12b835904a9012e04c828b062a055a020c19b040900ce145831502b500ae096804b04a9005e15d80c8802b057400a90a90532005c2dd83a305b200ac0e5868505ed00ae16c82750082060a00ac015006600aa025c00b011500ce14c80170066147c6df80ae806700548548299002e16ec0198177031100ce00a90a90532005c2dd82f7071208340258189118203dc1d18279053e36fc8b083490e8e15ac46d8363019e00cc163404b85ee42a42dd8189041a0e2402585a9002a34e414c801704f233bc14f830d1b7e0d24057873311b621240678437021e0e747b58d7b0b91012e00a8d392152109a019c71300de154c82a4015a15216ec00a8188805312a408785a902860c0c08c8813102a17cc3f1834c802b0bdc00a90a90052023417680af0a3e043c019857d0f86012c3eb874f16d60e7430b82c2809700cc3e1801500520bb405790a9011a012c3e1857d021e147c2d48143073a0c0c1618813102a1f8c5d88ba70952027c2674033805200cc5e3404ba1c62daa019c01500520bdc1768337215216ec02580f70fae1d3c08d8033010203aa025c01500520bb405790a9011a438c11c804b1a0e06ec686404b82322ed2019c48f172100a611b8015802a072c00a8299002e0e2c014828f076220b48b783df05ed00a600a811f0532005c17b84c907bd005612890a90b7606242cd838b0f5a0a6400b806d2126206c00a8449215216ec1d183c5030621b4106876b0096199c2aa8081019602bc019811b06be3c0c7738f211e2237ac20d802880970e2c8498299002e16ec8548015030608343b583c5074601b4348859b05021eb440d84490196153c057804b07e206dc08190710176190421d404b87f616ec0c1886d0466046c1af8f031dce00a4025807900be3bc478b81c500ae20ac827818f1e2100a60a78deb025e07747558159055e1d0401440cb8532021c00b40158532005c00a85bb00da0cec1bf83a3078e147c29a852b0a660eec095814d028235d2036c81b010e35a200ad0a90532005c2dd806d0196005419d837f07460f1c14f83a9061a04e40868303102a201409e807502570f443df83d481970e2c84986910b360a0431287ad00da16ec40d8555019611248548299002e06240c183a3078e0a7c10680810cce033c0c582b9031a02bc08d835f02563c6c7888f211dce37ac36a842109cd06362dd876d031104e61ee87c90f863462036c06d0b7642a40c1818904a20a6400b837f07460f1c2dd81388317424c174845904150036006871a819717942f380ca829b3d5c15c853a82730dfc1d890930eda0ba4351854f057236bc096834908b2064a08cc39d081d03b687c82c9029a143c25d40eb8946048a06cc4092005027e23385f2812345bc048404183e20102014cdeb1d1a00a4734406f892a0d4401f86e280db206c128406785f605b200bc06721c6057403390a903aa11cc26f811b046e072c28f85a50b760e9c00b818b018e36040c1859d05221ccc075839f021e22a416b860d102a129c2ac88050fc60b0c279847b07c601b438e818c80db0a4411b81cb041a0cdc06c809f0bc212dc036806f027a2d9418e8b0881d70e9c6c084df02360cdc5718111023103661d388ed0e920fd200bc0d909be046c11b81cb0b76060c106839f115220543f18805021e0e9c28f85a501d623a46c080db01da04e403780c7002e01b41f1821709e503ae1d3845081b308dc046caf70f862bca033c47302ba07548548243073e023406c81cb06fe0cc41d0828f021e147c26f85bb00ce1ccc3ac87550c1a1564161847b04a200fc06185730306110c2ce85e108c1019e14f8331051e0e841bf87b70046019c2b7800d01d5036625e82f6811b11cc0ea90a902ba116c2dd81cb04a2090c243848d09be046c087851f10da031c23f8553030603641d3839f115220544278805021e147c10688c101ee028c24d849506fe0c341e2813d00de0a841f7842b011a1b9a24dc10f06fe1c6c144849b0f7e2c441338b6c8937118c7458bc9065e10a2243c4df0236043c28f85bb0a9e11fe06384451d19116e854847309be046c0ea815d048616ec40d854f03e611cc087851f03aa42a40638e8d016e) (ReplayFast.packedGroup 6 0x3ec08f81d1010a444403687bd21c603c208fc1010266010c33e806d070a1a52059c11f029a03ec036815501fe05e413c813304ea040433e83a30f7a03c487187a5023604dc0a580b282ab05340368279026609d4080867d023e066412e90a10262057404a820902a905761169160829b09740cc837f023e09e409982750202424c3958131214203fa08fc7ef10f20dfc8b090a90ac6042c0c1409f8bca3cfa037c113064e03ea021c44d0ef204c4080867f0265010608781111819000e0bc8119026e044c020806d008603c482e812b21321db42d180af0a32000a021c1790232067c0374041822604dc0bc8119074e03e42d7815d00820e9c1c18179023204dc089816b02561664189810d06ee050c04f82ed023603ec08f81010086066c771814d00ce0d2413c91610e8a1e243c588770ad61214370411f81f60bb405781790232051c02d811f00cd057607880e9033e01163998259015d0106099838302f2046409b811302d604ac2cc831306ee1e743cd839d0f7a03c407c82ed0b5e02bc0b9884311e6011406d810b012a428c074804110261ccc124856b02ee05d40ae867d11d204020bbc1130b0e1e8409888e9020207fc00741758b32036c82286f709b5011609987bd01e20bb40578173108620040bc81190b5e05ac0958313021a0ddc1458143054e1bdc09d90a301d21444270824f0e66011412481310ad63d220b9c179023216bc852416b86260ddc3cd828b01ce1bfc153884304261a0c399810d203e428c11f85a32112019a0aec13300da19ec0984157806202ba005c415001608420a5c00b0de904e6005894a826f002c5b4413380162efa098c00b173104ae0058bae8233002c578411380162d52080c00b164d03fe0058ad281f7002c58640f980162e92078c00b178101960058b8a80b3016403240ef8652038205ec5af027102ee47d831d16b902d61b882650656406a059c31d1e0d029e1d885e2814b04c405e80a505a610547f940a5884243c2007c00b108a20d45aa8b27001e2c32051c4cd1689024e0058172811707bc044407fa1da18f40c5406d80162f0a033c00b167d017e0058b7a803309bc591401583e209d407c400b802a00643e7806700be002c8548bfe80cf017c00590a900321f340338ae103222bd2033c0190f8e42a402f800b002a300a00cc0192152017c005801517f9017e0b180190bb100d60a180668033005400c800b21522b8200cc00b006a00645ab87c916b241745a882ed015e06ec5a740358032002c5ab87c316b5006600a81f3006a42a40058b4f16b62b8403f8b17003215f426382db01e2075428f8477169500d617b90a900160bf45ad8ae100fe00d42be82ed169a02bc045851f203e22c42e1847b059a01b402f81d521c6024a036c3a704f201b2049c08b102a1f8c40b883b0b8216941d3800b01260a44156873304ba028c08986a709e62c245d0846b0191028e5b28b6309520462049cb4f15fa2d1c05b80c88117002c15190e3168e2d8c0bb816f03a901fe00581c080f30c3c0ab405f8cba12540998549014e10d402f80a3214e0ad47b64043a1be181c085402988c62d12005c15d215200a41a9800b00861f0c17680af00f2167c04f80fa80f3169457b8b13064e043c28f81cb11d2029406d82270b920e7c5a2400b80861f0c01482ed015e16941a9800b00362bdc87183e716dd002e014835300861f0c17680af001601e482e82e90dee090403f8aed0796086a03fc07f164606ec590407f8b4a01fc28981bb00062d8a03fc453167501e657b8b2d168a098c5d5404380162bcc01482ed015e169487183e716d501060a18078805342a42ec90a90082010c2ed83a700160d4c22b802904ea07c43a3822880530104021808b0016176c16d807f0052076c5e280d7173901fe005807e8117010402183530e561a4c352811680df1db405740438082002c08085a9077e09ac3b680af008601bc03f83e716d901be3b680af00160fb40458bc5175206ec01a806f1765022e00587c9006a043c1948b9b023a2ec42bc84a501ce04da021c76d015e002c021808b00fd010e0218b4281170ba4395861f00161f2401a8321173501fe3e4819f16d501be08e8b9c80872f14595826317510106128800ba152002a01fc4b10305002e0ae81f3001500a6598819f1685002e0ae82990b7600a4018803f00820d248b08279016601fc3aa882d0ac615b400583ed030600641c1806f03d2052c21482ab0aa64312020c03f084e05740148031015e0bf42188043073e05ac4098815101220d440280190fee0f3c1c1859d08520c9c23680db021623a404a83cd06e6010201fd0e3005305740148437084e00fc1a48dbf0e6602bc83b80b5061a06b43ec403f82ba0bf40148431086e0e6c213804302d6204c06383a7007e022c05785b7049a1eda045c39b02860a2c26f819f0226046c5958d8d2091010e2228430807f0e6c063828b05b605d413d80c3033e044c08d830d179210bc6c6837702ca3a22014c5bb030600a41a4874502ba027c1c1803f19dd00a62dd818302ba031c17680af013e0bf41d3811b1b02024c07f818d00862d1485d8b3115f62c541bb8029102620541ce81130622147c0cd8b3b108a1f8c2e480ef054a036c4538b348087050c1cf816f016e204c40c804301162be457f8b1306e607b4145879b0371)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce4075867702623dec023401580ca03c400180c5002a1ef4036859f20561cac03b861f022d005603280f1010a03e403c813109020314360806501e2000c1d0817902320e0c089872b006202bc0878635002e019c07d908701ea00543b4810080f303e403280f1000603140bc81190f7a01b42ed811d0202098c0334065a1c6000a023c04716e242740324047808e1b0403287cb171e14545af809b053a2d2c04b804701c2410403c8865100a019428885470a822e1c10780ae8137028402340978136025a023c0bf171e1f045c68047019612245c84047808e02fc0688b8e808f03bc5c680cb00ca02fc2578497008e1542077c0e1166a032c2ed8855017e2e3c0188b5f063603846518acb06de0ee44318809171a0194565836f0196125c69c869d008e049c0a88446819702fc5c7806501962b2c19680e1166a05ec573812d01de2d2c1b5801d0816055c5af40ef80ca02fc0658acb000a05ec5738b8f01de2e4440d822102422e1c057830116bd03be05f80ee825b038459a8065000a02fc5c78261163a1afc06840cb817e2e3c06580d18f822e42065c0e1166a0e5c03280051706053c05f8b8f076a164435f8b1d01a209841758677064a1ebc1c58b4a817f019428a8b5f017e2b2c1b780e11946032c0d19155015e1ccc0888b3506da2c0a05fc005017e0192077c7c1171d03a6175834b03c103863be806481a7044418c8308816702cc0698ecf08423b4a069c41b082a3b7205dc0bb1601014e85490e30f3a1b0401380d3030206cc02940d38f3a1b04871909d004d03465658b71163a2e0c1178b3481972b2c573851516be0dbc5c28b3502de407c43082e1160502fe0d9805302122e440bd85b322c214545af8319015e0dc41da8ae71e62102a056c7c50009026e2c981e5028e16cc17487db0e561c2c24f845508b215d409680d30212026a050c7c51721025e84e80cc80b3110406540038006031202bc7cb000900fe1c983950736017c00b82ac80570df407d4027815a001404b806d02c600fc0c1872b0d2e0ba4050827907460aa4885838501a236fc1a48057048a00ac37680bf0c76420415c82530dca1cb40fb849d00b2009a01fc03f01c21d7c0b183a7018e360409b831f00ce03ec07c81af016e3a5c743833d03c6046a01fc163007e03c2070c1630eda052a06cc0e101d203640778e428267043c0888c08811b02341368cfc823f3eec7e384031c5103fe76781251e1d021e177808716fd03261b380c881df03a42038e5481d3038406c841d080a391206cc421083e0362070c2b31c02108c2068ffc816b10b41794045808a0a1c11e85068167375c6ed84131bbd0236136810d1839021e1958319189d01161438045082a0ff472240459c7210247f240438172007a01dc11101c2155c1254005800a42a45794005807604cc0028bc70f36010c057804516fa1f045e2851516d619640468733014e2d02022c043015e043c2d6803b026605fc2ea8ad50e6603a45b58515178a149407740438266010c5be808700622dac086839d00862df40028bc7007604cc2c581490e661752021c0ff00760c8c1cc8005178e0ddc3cd828b0f822f143d38b4102ca0072002c163008606040028bc502660e4405980af05d21c540c28b7d007614543be8044800b00ec0218b7d06460e641b58133000a2ec4073852f0efa1bbc0a68b4116d6172400e828b0aba0592002c391016602bc099853900862df401d877d0dde0e04002804596822dac00e804510b902ce0218b7d007604cc00d90fb17622054423884f178a17f408f4045826616cc34982e4807702cc0228bc516ae04cc05a8ad50b2605fc1c48b7d065a05343e08bc70b2a1df439587230dde0d745a08bb116d614bc01d8815203e2014430813b00a2036c594810b044a0cfc15f414d8266043408fc6ef16d503fe0188b6a816b04cc2d9821521322df2059c0b300862df2059c13316ae02445e380450f822f12048c5910b7101165ab81330a2a2dac0228b0f00862df4099829d178e1e9c01d8b41203e218405a40458266010c0b18181008a2dac04880f70e3a027e2a384d8812304cc14e8bc7176202bc0218b7d07320b5c39983710632102c0538b4104ca2c3a043c17f15a90116377813280874274099403ba14616bc5d3401b8a32006a00ec10d00f20a54149401b8646039c1db401780ce0f1401d80fb105a005c197806f063a03c409b83a306fe0a3c04882c0802f0f0c07d8017022609e409982750202006c03687bd01e2010c1e2803b03363d3c04f81a9105a0e8c17680af003a3d3430c90a90692438c1f581190e660f0409b401d8d8e3d4200dc3c5007609d408080fb002e044c0cd82790266006c078908720f1006e00e801b0262073c07f4017802e0f1401d837f057e0a241fb8137074603e404380f1008a02b68548118808b0e7408685af214620544278639008a0b72043c7a5215202bc08c82010691005e00b80f1018a0e8c06d817901ee046409587a521c602bc0a5809d026e14641b2401784f204cc00b80858f7a01b200bc3c507460dfc07d82790266192c3af882d04ea206c095852f010a005c0fc80c507be021c843854f1fad021608087ab05d213fc07f8131015a069c04c8e7e808709d40808279026619dc021867d00da0e14849403b878a09d4059862900760fcc3b282790266) (ReplayFast.packedGroup 6 0x25408c80010b6603b440a87e3000e003c05781090442042a007c0a9021e00ac652800e800f025408c81630002031c24b80ed016e001c02c82cb015e02a401585cd1d3501660848221014e2e72003c0b7102a213c40b87e5012a000408c817f0b6603b423d80590f6603e439980af0dd604241108087023a2dbc086845d000d047680f8861102a213c1b8901b0f8208ec3b38b6c812b16bc000811902fe164c2d9849701da11ec17c8b3316e6204c40b8815073e02dc220821f0fca201407c84750f721bac057835516ba0424110810d010e2dfc5c080c50792161c09e80db012a0c2a08cc163022f01dc0c04115815e00c459840f98b5a02dc22080f8822701cc5ce410b96861f045a2410596ea2ea43e08baa8043159c010406b8056400a01bc06b006d02ee47d80ba81432c141328b36812302447f58e3501423f82048c09101a202547fd40919c82024472640f181e23eb2081c00517921f2c5c041018206040406180bf1c59040e7dd8e29019e3f42080ce2501123efa07ecf1d01863c4a07dc0951e2902ae32a87ba80cf0cac0334037820600dc05540f9805611d207acfd11f76024c7e340f19c3a02547d340ef8142024470c40ed89320002005c6d1001503ae71f808f1c9503967f89001012a394a070c17b0001037e0ac82ce81bb173400040bd80021f2c00286bf014f1f045cf409982fe000203bd09d000101b6040801480cf01b4011813e809716cc00040178102005a019c001006602bc25485170b2a1bbc1d98b5d032a2b92019c00100622d740198ac9044242a42ca800515ca0ec40868b3300962dcc05e8b74809700042ca83b1166642a45728221000a176c2274033800200c45ae80330b2212d43af804b00ee1bb407e80670e420ac203bc14f009b45540c0404b800200c45ae8b73009645540538ae51666013458d86bf075e0012026c3790469012e000803116ba00cc2c884b50ebe1bb402680670f5e1c841c78b4900962c6a026c6ed0eae00040fd804d0efa2c6c00284dd166500ce00085910b661ea403b82e90f5a2d245648355071e1edc58d8033015e00c407e8b5d00962dca019c0010b221eb41c78b1b0b660d543db82e9159201dc5a487a907a600cc04c8b5d07d22dca06cc7c515b103561fd90b4808f109402340d18832011a067c41b008d032e20b8046819311f402340c58a6e011a061c415008d02fe20980468167107c02340a98a46011a052c521008d02862068046813b1024023409b880e011a04bc405008d0256201804681271004023409187fe011a047c3fd008d022e21180468113108402340858c92011a03cc1090595002e017800a80ef024400040758b2a0002039c29d000100a60148af680e300145a487c516b501be208804680db14b402340678f5e0b543d440658926000202fc2e90b8a017c03283e10f650196395868b0cae02a43d9405f80be0ba43c685510442199a02fc2e90e560e442e284d30996023c887405b885e2bd2013c027008d0126052843f008d01162458046807f011c05982e7022900d618b804680570f940234027823e1f7c71284091f71008e03a8046802f10f406c8046802b10e40228046801b03b4023400387ae011a000c0010006003400a80f100be005c0b08056802f003400a8092801b003405780310001003606281790232000c00083310712051c1ed81eb001a01b4178816101f2097400b8e110009003600a80f1018a05e408c80270256149426f800300020cc41d0828f0712051c3ce802b1126033c06d86e90c46430c8388023001a037c47f402b8b061e6c254810f0b5a050c80f889d037a059c276846f01f1009e0018001018a051c1c483db0662061a00ad0e30001003e279855b09e10006000873322aa062410b8001826e000c0628001007e003c0578111020a05e41d38119055a16b40b48017102a213c015400f85da0e92000c001001e01b409b80c501e2024c3de8179000a046407c80fb021a00546df8067039205b200ac137018a0c7c0bc8119021a03e42d780fb015e046c00a8525078a428c40a8805109e04f40af81cd1df10006007806d026e000c14c80c5029e04e48548119073a009c07880930f7a42643b680050b4603e4057814b002a0c3407d852521460b5c7b58cc7032a204c40a812b069e0a342af8805109e1f8c460813d02be13cc04a8073009211c40448000804f42a40018027066e0622013c1092152000c0c483a7002a0ab400280f90d6e005a00ac189018a000c1c48cef0186040407c814b023204dc03380b7019203ea007c0c5026e000c68780f1001e05e440d876d023204ac18080ae801f000c0628d0f01e21e7401387cb00bd000e0828003018a0e0c00a800500de03ec03280f102f204640898147027200c409080af013a01b407c810f0a4a0ddc37d800f00b6019c1cf816d016e331c4098817102a036c07380dd01ca23d43f2880511d204ac09e81310b3201c42c380350882042c0ce84ab012a1a0433c808b01aa06ac23c86bb0385003e03280f10226031400a80050006048403686fb02f2046401880af021e0e0c07d83a10202066c148800f002e0f1c17a836107b23ba2007c015000a000c06280fb02f2046401880af021e040414887330226066c03280f1024201b437d837701f201bc0f6816d04be204c40a800f106a23d43f18095040e)) (q (ReplayFast.packedGroup 6 0xc32e8109027e231a015c2d1175500561ca8e94801342a4003807715c9000e089804300061e4c06e811300d9000e06e8003023a438c089910901ea009c01b80ba8007044c00180790029000e0018113023a02d403480908007047405a811d0226000c01b812701360494049800900e600e402e82cf01be03840578447021e044401d90e300fe00aa01dc10700f6130201cc113013604943ee809280570104688810d1859000e08980430226022406e800301020252001c11d000600e401d802b015e049c087811115da01bc8718bca805700ec01c802b0f0e022409380a7008a00fc1fc808280770474057803b007f044c01b80dd010202ec013403b821e00e4015878701ba02240898127007e0fe40418081007500fe089811d024e033c57640398226047409380e1015e043c57680cf005603740708127023a02bc0878aed0f1a0ba43c38089022600fc0468c230b0600e201fc787023a02bc02280db01c2049c0878aed0952191c08985110b02131444c822b010200fa022c04509d23ee40928ecc808b3f140928ed4807703f407240398952191c2888307028200ec2628899045600fc01c805d11b204da01fc02701ca04a427480468077036c092813709c6009a001c037023a000c07080af021e2b92001c11d015e044c04480dd00561e3400180630f0e00dc08e8127022200fc01d80f100a61eb404e804502820dec07f4063822604940408026807f04440858511011e0fe41d58307010601840318081007d023e1bd8ced19d233d45eb84a90b0206c201dc0270076023a001c02b0f0e1e3404480370226049c28880a7021e135c5768bcd0282038c0a580031831029e08e80ae8007043c5768bcd182612a42c188b900060302048c0bf014d00ae06e811301360054044811d024e02bc04880a7024a024c01d80e101a200ac06140d1821e049c57680dd022604747f080cf8006438c04640c3a1c604ca048c015012202fc0878125012600ec0708aea817f03bc0678f0c80ff01fc26b408f9d8e3b0c0478ec4813b049c03982e90105022608e80d10226020406e8297002901fe3e28c10801300243ee403781ee03d407580dd0226022407a80eb01ba044c0938037044601cc3c68101024a04a403f81231bae02fc6ef407f8132020a01bc135023a02bc2608113023a0274093803700fd027607a80dd01ee005204ac0951e1e03ec6f44095812a02740618f0c81fb009c09180fd025a04bc04a40fd825203f2096cea7013a374a07ec4e9024a376207bc787052103d6089808081df02fc0478f1881d7047409a80d1a1c6046a067c0d1014d01ee03d830681170a0c42d808a819b04b408c81048193013c2a8409381d6024a034d08f00d20052044c0c901fa033c0448f0e809f01dc0274095812a3792027c127009e0cfc07786ea809f049c08f80f501ba02040a880270022021c14780cd024e047c33380dd118203dc1c482bf009e21e43714151823e010a07ac11f01ba02040218014813703d404d808f017e3f2a04dcfbf01363ee2075c0eb013602fc76640eb9db6023c76940e581ca03ac061809d1fd1025e054809680fb01f400f409381263b72068c09b1e2503266f48de5017e37b2045c08b1f523ebc0688e1e81273b5c0498ece8123032400e40598102024402c809102a238dc0478e4282a3024404e80c31fc505360968104805b00b404fc0050f8a040a01ec61b007a1e62000c09f0001017e02f800082971b2c000414383420002021c043000101e603c8000827f06cc000413d837e000200fc01f000104ee165800080ab0154000413984060002016c02d000104de887800082631afc000412d8b620002095c5390001049e2a38000823f1514000411d8a82000208cc53f000104562c680008227152c000410b8b6a0002082c5cf000103e62c9800081e3164400040cb8b1e0002045c08b1f4e033c70e408b8116032c70c40ef8b8a000205ec5e3000102ce05786b30236077c2608f0a814f3c3c78a80931e390116022801c801b10ec00640a181e202840778fa4814303c407780d11c35025e0158f16812b023c6f3406f895214640e34045808a001202cc0b3012e01bc719401d803a01dc5b9401d803a01461d68074803b2d8400e80a71599007600090a915d200743778b60803b000400e8b9f06e20144057831908161df40504051803a2e7c0848094803b00042ca83b1166e007405782210212016200ec319000243ec80f886100a22c7c35f800504d200745a680bd0225029e053810515d200043be8b370baa1ccc5c9816f102a043442780f8820b00040bd8acd02fa029a07cc37d1609029e5b9814f066902563e08b9c80b300143e58b9c80770b3c3ee402580ee2c6c595803b00ee033459580771636000401280af0442015a012c02500ee2c6a012cb2b004a00ee3e08b2c804b009458b8b2b0f96206c0028b2302c242a458c830115b900965958001004a00ec3778b1880770e5426a4025804a0004429881921f60162012cb2b0a4a0c94561802516321cd401d405982f62b72012cac316561f040eb8b2d1646009402b4007800e003e3be8000800f000408c800702fe003c08482210209003e0008119000e05fc07680af0152043c5ba90fb102a2014007813d00462c1a007c319065a2d8c28a8ba8800f02541cc800711e205bc4548114800f) (ReplayFast.packedGroup 5 0x42401080170042008c00581f500f900a60038011076a176c04f402780f2027a012c007015900860258143003f42a40038011000a1f2c003801100060ed4002809f0bb60094137800f003d004600880310096001c057801100ee008400290e3075a2dfc5ba8143000e012c0428667014a02ac0354021800e004403b90e316fe0eb401080070096047c33380ab002d004603b90a9004e2dfc09e801116e9009e0038027015e2d748548ae50602067c5bb8b49103600d2013c029004e001c0848b7f02560082013c10916fe031403a83b10766001c0028b7f010a2dd406380370cce3a72010cb77006600d200fc007000a009457a8b4305fe2ea2009c36f01a5002e001803c8013004c003c00900721d7c003801f0076002c8aa8081004200bc27e8031067e009a004c007003e042c004803b01c2002c040802100062dfc56b8b1117660dbc03340218016001c024802100b100ee09a801e806f00dc572401f80ee41cc003804b00160414001802f0062007c043833f001602040038026806f02dc599402380f2008c00180368047008c01d87890099008e01d8109015e02a4040800301c200fc199887d098237ac0118011160d00fe871833880771e2414840358ebe00d4002403980ee01441774017802e00de040800c802f037401780168053019401440358f7a040a017c003019100a606580cc803f007c32a80b90299002608a8008804318f4025800b076615840d280608013013c0824007a152003c0048007004202645724021800e0ed457580ed00222bd41628aeb001203b409880b1024212e485580af0276046c26080348023000c084807921c602bc08d84c1012d00260c083b50011002e01b807700160d04005803700ee0044854804b00aa003c375802104fa04c401f80b28043012c3dc83550dd6007c005803700ee0044854805501da1b9432b803f016603c4010400ba15200bc08c8077001600dc08b803b005200e443c876b01e604e201dc0af001e012c35086eb04fa30d408d8087067e1304779403981da00bc08b8147023201dc005804b00aa003c01b802904fa00e402f86e48073012c42b90d1108200e4375875c80530464057800f018e01dc025803702621bac08d8087067e13040148e8a8073420c05e833f21e900be076804b020a01dc8549072801742a402586eb006e002c03b80868017012c01c86eb007e046c007803701da1b0401d8077067e3c1c780818101f204142198eff1bc6002c307802f08963bcc06a827d10de3c240fe8db4807f03b401f403b81da00ec01fc0cd00ee41ca01dc0af00961bac260402980b600a43e0815a807303b436f403781da))) (q (q (ReplayFast.packedGroup 4 0x42a45d08b3b01ae2bb2008c0070002002c10e8073001200740028ac5162e0b7c5a7400b801642a40098ba8800742a400880030fa9004e005800f0025000e000800b001e004c03980028027001c004801d000a2bd406b8b428007000417486f700a2002400e84410b02000c08480af023614642d584c11b4e368c24882d101ce2b82008d0a90002002c5758ba900e604245a7801b015d000600380050f8a012c003800b17921d8c0848b6f015e0e5418c811100022b640708af70546205480f884f10c2003c0518b4507720d0c1338b128003012c00383b500162f243b18b6f021202bc0888319072a00445da887500120074002814f06de16241ad8181165a4554399814900e21c741c3801302a6036c0004013800e0e5440388090426218c16e83b9051208c40514011800e012c005800500221f145e4876302122dbc00980ae8023004400380d900090046012800b001200745e4800321c604240708b6f015e046c57b85190222369c015400d81c22bb2005c00700ad00260038011076a007c0048065027a00b2004c0070102002c0048109003e199c00883b5001e022a004c0810096001c005801f00220ed4004800d01560ec4045400d80220ed400f800b001a002688480090692001c42d82830141002e0038011076a176c01080270052) (ReplayFast.packedGroup 2 0x20244318323108e0da439d8677043a005407490e316310036003800b0002000c0b880af076a1f6c0c08011043a001456190e322aa09bc0ec8ac68007001c0048001001601cc0018b5106460dac00e800521c604245b280af072a004c591801906b6102c0068ace8027001c00580010006002400e80050432)) (q (ReplayFast.packedGroup 1 0x2ccc854800700ee0004004801d000a0ebc5724001800e0014000800b00060874006827104de2be2006c009001a002c00080030fb6004400e8589028a) (ReplayFast.packedGroup 0 0x3b8001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25991 : (runProg 6 (evenMask 217) (s25991,get4 s25991 0) p25991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h98 h103 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7774,(R u1 Z3 1)⟩,⟨Z1102,Z4435,Z1102,Z1102⟩,⟨Z1821,Z5244,Z1821,Z1821⟩,⟨(R u113 Z2520 113),Z6800,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3656,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4650,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2033,Z5428,Z2033,Z2033⟩,⟨Z2751,Z6989,Z2751,Z2751⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3978 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1407,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1407,Z1407⟩,⟨Z2225,Z5677,Z2225,Z2225⟩,⟨Z2967,Z7345,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4162,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z5974,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,Z7581,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z4499,Z1136,Z1136⟩,⟨Z1837,Z5282,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6824,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨Z1327,Z4687,Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),Z5521,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2776,Z7175,Z2776,Z2776⟩⟩,⟨⟨Z564,(R (R Z4002 u8 8) u72 72),Z564,Z564⟩,⟨Z1424,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1424,Z1424⟩,⟨Z2250,Z5714,Z2250,Z2250⟩,⟨Z2990,Z7377,Z2990,Z2990⟩⟩,⟨⟨Z907,Z4219,Z907,Z907⟩,⟨(R u93 Z1580 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6262,Z2381,Z2381⟩,⟨(R u64 Z3170 64),Z7640,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z4535,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5348 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z4724,Z1355,Z1355⟩,⟨Z2156,Z5598,Z2156,Z2156⟩,⟨Z2840,Z7235,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4023 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4822 u8 8) u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2274,Z5750,Z2274,Z2274⟩,⟨(R Z3024 u63 63),Z7507,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z988,(R Z4262 u84 84),Z988,Z988⟩,⟨(R u80 Z1644 80),(R (R Z4895 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2452 64),Z6522,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3277 64),(R Z7692 u98 98),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R Z4591 u103 103),Z1203,Z1203⟩,⟨Z1974,(R Z5377 u84 84),Z1974,Z1974⟩,⟨(R Z2676 u84 84),(R Z6878 u119 119),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u12 Z471 12),Z3848,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1385,(R (R Z4771 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2192,Z5639,Z2192,Z2192⟩,⟨(R (R Z2888 u119 119) u128 128),Z7308,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4043 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1491 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R Z5820 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3053 64),Z7532,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1005,Z4351,Z1005,Z1005⟩,⟨Z1736,Z5150,Z1736,Z1736⟩,⟨(R u49 Z2503 49),Z6767,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3328,(R Z7733 u98 98),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7779,(R u65 Z19 65)⟩,⟨Z1118,Z4458,Z1118,Z1118⟩,⟨Z1825,(R Z5250 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z218,Z3675,Z218,Z218⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨Z2041,Z5455,Z2041,Z2041⟩,⟨Z2759,Z7056,Z2759,Z2759⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z3983 u8 8) u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1411,Z1411⟩,⟨Z2237,Z5689,Z2237,Z2237⟩,⟨Z2972,(R Z7349 u119 119),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4175,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z5994,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3087,(R Z7590 u98 98),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,Z4514,Z1143,Z1143⟩,⟨Z1851,Z5295,Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z6831,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3737,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,Z4700,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,Z7180,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4007 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1429 12),(R (R Z4809 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2254,Z5721,Z2254,Z2254⟩,⟨Z2994,Z7489,Z2994,Z2994⟩⟩,⟨⟨(R Z932 u84 84),Z4230,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6270,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7646 u98 98),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z4540,Z1175,Z1175⟩,⟨Z1924,(R (R Z5355 u84 84) u103 103),Z1924,Z1924⟩,⟨Z2645,Z6853,Z2645,Z2645⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3800,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,(R (R Z4757 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2161,Z5604,Z2161,Z2161⟩,⟨Z2847,Z7243,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4028 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2282,Z5775,Z2282,Z2282⟩,⟨(R u127 Z3030 127),Z7514,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z993,(R Z4276 u84 84),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4901 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2474 80),Z6574,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3281 64),Z7698,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,Z4607,Z1210,Z1210⟩,⟨Z1983,(R Z5385 u84 84),Z1983,Z1983⟩,⟨(R Z2680 u84 84),Z6925,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z478,Z3856,Z478,Z478⟩,⟨Z1390,(R (R Z4775 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨Z2893,Z7317,Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),(R Z4126 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R (R Z4844 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z5840,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3059 64),(R Z7542 u119 119),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1009,Z4371,Z1009,Z1009⟩,⟨Z1783,(R Z5195 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2508 113),Z6771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z7739 u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7800,(R u65 Z23 65)⟩,⟨Z1124,(R Z4483 u103 103),Z1124,Z1124⟩,⟨Z1829,Z5256,Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4664,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),Z5468,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2768,Z7087,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z3990 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1415,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1415,Z1415⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨Z2979,(R Z7355 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4199,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6182,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R Z7614 u119 119),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,(R Z4523 u103 103),Z1147,Z1147⟩,⟨Z1863,Z5308,Z1863,Z1863⟩,⟨(R u49 Z2587 49),Z6836,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3758,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1345,Z4710,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5540,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z7207,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4012 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1440,(R (R Z4814 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2259,Z5734,Z2259,Z2259⟩,⟨Z2998,Z7495,Z2998,Z2998⟩⟩,⟨⟨Z959,Z4236,Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4885 u8 8) u72 72),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2409 109),Z6358,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3209 u125 125),Z7668,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1186,Z4546,Z1186,Z1186⟩,⟨Z1946,(R Z5363 u84 84),Z1946,Z1946⟩,⟨Z2651,Z6858,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z4762 u8 8) u72 72),Z1366,Z1366⟩,⟨Z2175,Z5612,Z2175,Z2175⟩,⟨Z2856,(R Z7250 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4032 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1479 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2292 u76 76),Z5786,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3035,(R Z7518 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z997,(R Z4294 u84 84),Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5084 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6741,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7706,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3639,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1219,(R Z4627 u103 103),Z1219,Z1219⟩,⟨Z1996,(R Z5399 u84 84),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6951,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨Z1394,(R (R Z4779 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2213,Z5659,Z2213,Z2213⟩,⟨(R u113 Z2933 113),Z7325,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4139,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5857,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3064 64),(R Z7548 u119 119),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4392 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z5206 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),Z6776,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z7746 u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7827 u119 119),(R u65 Z27 65)⟩,⟨Z1132,Z4494,Z1132,Z1132⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6819 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3712,Z267,Z267⟩,⟨Z1307,Z4679,Z1307,Z1307⟩,⟨Z2073,(R Z5485 u103 103),Z2073,Z2073⟩,⟨Z2772,(R Z7130 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3995 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z4801 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2246 12),Z5705,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2985,Z7364,Z2985,Z2985⟩⟩,⟨⟨Z883,Z4207,Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6241,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3101 u128 128),Z7634,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z4530,Z1154,Z1154⟩,⟨(R Z1867 u98 98),(R Z5327 u84 84),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2591 49),(R Z6842 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1349,Z4715,Z1349,Z1349⟩,⟨Z2150,Z5581,Z2150,Z2150⟩,⟨Z2803,Z7216,Z2803,Z2803⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2269,Z5744,Z2269,Z2269⟩,⟨(R Z3020 u63 63),Z7503,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R Z983 u84 84),Z4247,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z4890 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6402,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7688 u98 98),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u119 119),(R Z4559 u103 103),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1966,(R Z5373 u84 84),Z1966,Z1966⟩,⟨Z2665,(R Z6865 u119 119),Z2665,Z2665⟩⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,⟨Z1380,(R (R Z4766 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2186 u98 98),Z5621,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2879,Z7258,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4038 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),(R (R Z4835 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5799,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 Z3043 127),(R Z7524 u98 98),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z1001,(R Z4306 u84 84),Z1001,Z1001⟩,⟨Z1727,Z5138,Z1727,Z1727⟩,⟨(R u49 Z2496 49),Z6755,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,Z7713,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3645,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1236,(R Z4636 u103 103),Z1236,Z1236⟩,⟨Z2003,(R Z5408 u84 84),Z2003,Z2003⟩,⟨Z2742,Z6962,Z2742,Z2742⟩⟩,⟨⟨Z505,Z3876,Z505,Z505⟩,⟨Z1401,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1401,Z1401⟩,⟨Z2220,Z5669,Z2220,Z2220⟩,⟨Z2958,(R Z7339 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z806 80),Z4147,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z5864,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3069 64),Z7571,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4415,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R Z5227 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6796 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,(R Z7751 u98 98),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,Z7776,(R u1 Z4 1)⟩,⟨Z1108,(R Z4439 u103 103),Z1108,Z1108⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3671,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1251 u72 72),Z4651,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2035,Z5432,Z2035,Z2035⟩,⟨Z2754,(R Z6994 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z510,(R (R Z3979 u8 8) u72 72),Z510,Z510⟩,⟨Z1408,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1408,Z1408⟩,⟨Z2229,Z5678,Z2229,Z2229⟩,⟨Z2968,Z7346,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4163,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),Z5978,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3081,Z7582,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,Z4503,Z1137,Z1137⟩,⟨Z1838,Z5283,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6826,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3724,Z291,Z291⟩,⟨Z1328,Z4695,Z1328,Z1328⟩,⟨(R (R Z2081 u72 72) u103 103),Z5522,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2777,Z7176,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4003 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1425 12),(R (R Z4806 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2251 12),Z5715,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2991,Z7378,Z2991,Z2991⟩⟩,⟨⟨Z908,(R Z4223 u103 103),Z908,Z908⟩,⟨(R u93 Z1581 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6265,Z2382,Z2382⟩,⟨(R u64 Z3173 64),Z7641,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z1169,Z4536,Z1169,Z1169⟩,⟨(R u109 Z1905 109),(R Z5349 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,(R (R Z4753 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2157,Z5599,Z2157,Z2157⟩,⟨(R u64 Z2842 64),(R Z7238 u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4024 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2276,Z5757,Z2276,Z2276⟩,⟨(R Z3025 u63 63),Z7509,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z990,(R Z4266 u84 84),Z990,Z990⟩,⟨(R u80 Z1646 80),(R (R Z4896 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2457 u16 16),Z6526,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3278 64),(R Z7694 u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,Z4595,Z1205,Z1205⟩,⟨(R Z1975 u98 98),(R Z5378 u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2677 u84 84),Z6887,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z472 12),Z3850,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1386,(R (R Z4772 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2197,Z5643,Z2197,Z2197⟩,⟨(R (R Z2890 u119 119) u128 128),Z7309,(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4044 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1493 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z5823 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,Z7539,Z3054,Z3054⟩⟩,⟨⟨Z1006,Z4355,Z1006,Z1006⟩,⟨Z1765,Z5153,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6768,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,(R Z7734 u98 98),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7797,(R u65 Z20 65)⟩,⟨Z1119,Z4459,Z1119,Z1119⟩,⟨Z1826,Z5253,Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R Z6808 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z4659,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z5457,Z2042,Z2042⟩,⟨Z2762,Z7057,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z3984 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1412,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1412,Z1412⟩,⟨Z2238,Z5690,Z2238,Z2238⟩,⟨Z2973,Z7350,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4179,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z6002,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3088,Z7598,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1144,Z4518,Z1144,Z1144⟩,⟨Z1852,Z5298,Z1852,Z1852⟩,⟨(R u49 Z2578 49),Z6832,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3738,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,Z4702,Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z5535,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2782,Z7181,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4008 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1430 12),(R (R Z4810 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2255 12),Z5722,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2995,Z7490,Z2995,Z2995⟩⟩,⟨⟨(R Z933 u84 84),Z4231,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z6286,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7647 u98 98),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,Z4542,Z1177,Z1177⟩,⟨Z1936,(R Z5358 u84 84),Z1936,Z1936⟩,⟨Z2646,Z6854,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u103 103),Z3810,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,(R (R Z4758 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2165,Z5605,Z2165,Z2165⟩,⟨(R u64 Z2851 64),Z7246,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4029 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2285,Z5777,Z2285,Z2285⟩,⟨(R u127 Z3031 127),Z7515,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z994,(R Z4286 u84 84),Z994,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5061,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6579,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3282 64),Z7699,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,Z4611,Z1212,Z1212⟩,⟨Z1984,(R Z5386 u84 84),Z1984,Z1984⟩,⟨Z2681,Z6947,Z2681,Z2681⟩⟩,⟨⟨Z484,Z3857,Z484,Z484⟩,⟨Z1391,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1391,Z1391⟩,⟨Z2210,(R Z5655 u103 103),Z2210,Z2210⟩,⟨(R u49 Z2895 49),Z7320,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4134,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5847,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,Z7543,Z3060,Z3060⟩⟩,⟨⟨Z1042,Z4378,Z1042,Z1042⟩,⟨Z1788,(R (R Z5200 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2509 113),Z6772,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7741 u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7809,(R u65 Z24 65)⟩,⟨Z1125,Z4487,Z1125,Z1125⟩,⟨Z1830,Z5259,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3707,Z244,Z244⟩,⟨(R u93 Z1287 93),Z4666,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z5469,Z2067,Z2067⟩,⟨Z2769,Z7088,Z2769,Z2769⟩⟩,⟨⟨Z531,(R (R Z3991 u8 8) u72 72),Z531,Z531⟩,⟨(R u12 Z1416 12),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2243,Z5698,Z2243,Z2243⟩,⟨Z2982,(R Z7356 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4202,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6190,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3098,Z7615,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R Z4524 u103 103),Z1148,Z1148⟩,⟨Z1864,Z5310,Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z6839 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1346,Z4711,Z1346,Z1346⟩,⟨Z2133,Z5556,Z2133,Z2133⟩,⟨Z2786,Z7208,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4014 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1443,(R (R Z4815 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u12 Z2260 12),Z5735,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,Z7496,Z2999,Z2999⟩⟩,⟨⟨Z960,Z4239,Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z4886 u8 8) u72 72),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6369,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7669 u119 119),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u119 119),Z4547,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1948,(R Z5368 u84 84),Z1948,Z1948⟩,⟨Z2652,Z6861,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R (R Z4763 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2178,Z5613,Z2178,Z2178⟩,⟨(R u64 Z2858 64),(R Z7251 u98 98),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4034 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2293 u76 76),(R Z5793 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3037 127),Z7519,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z998,(R Z4296 u84 84),Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5112,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z6748,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7707,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3641,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1226 u8 8),(R Z4630 u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1998,(R Z5403 u84 84),Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z6954,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3873,Z502,Z502⟩,⟨Z1395,(R (R Z4780 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2214,Z5660,Z2214,Z2214⟩,⟨(R u113 Z2934 113),Z7332,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4142,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z5858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3065 64),Z7549,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4402,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5219,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z6793,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7748 u98 98),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z4495,Z1133,Z1133⟩,⟨Z1834,(R Z5277 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6820,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3715,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1321,Z4683,Z1321,Z1321⟩,⟨(R Z2077 u103 103),Z5489,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2773,Z7138,Z2773,Z2773⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3996 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1420,(R (R Z4802 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2247,Z5708,Z2247,Z2247⟩,⟨Z2987,Z7370,Z2987,Z2987⟩⟩,⟨⟨Z894,Z4210,Z894,Z894⟩,⟨(R u29 Z1564 29),(R (R Z4872 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6242,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7636,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z4531,Z1155,Z1155⟩,⟨(R Z1868 u98 98),(R Z5341 u84 84),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2603 113),(R Z6843 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3764,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1352,Z4716,Z1352,Z1352⟩,⟨Z2151,Z5584,Z2151,Z2151⟩,⟨Z2806,Z7220,Z2806,Z2806⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z4819 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2270,Z5745,Z2270,Z2270⟩,⟨(R Z3021 u63 63),Z7504,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4256 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1638 80),(R (R Z4891 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7689 u98 98),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u119 119),(R Z4560 u103 103),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z1971 u98 98),(R (R Z5374 u84 84) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2668,Z6866,Z2668,Z2668⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1381,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1381,Z1381⟩,⟨(R Z2187 u98 98),(R Z5629 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2882,Z7259,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4039 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1487 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z5811,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3044 127),(R Z7526 u98 98),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z1002,(R Z4308 u84 84),Z1002,Z1002⟩,⟨Z1733,Z5139,Z1733,Z1733⟩,⟨(R u49 Z2497 49),Z6756,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,Z7715,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3647,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1242,(R Z4639 u103 103),Z1242,Z1242⟩,⟨Z2030,(R Z5412 u84 84),Z2030,Z2030⟩,⟨Z2748,(R Z6967 u119 119),Z2748,Z2748⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1402,Z1402⟩,⟨Z2221,Z5670,Z2221,Z2221⟩,⟨Z2959,Z7340,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z807 80),Z4155,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5866,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3070 64),Z7572,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1091,Z4416,Z1091,Z1091⟩,⟨Z1818,Z5232,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z7777,(R u1 Z12 1)⟩,⟨Z1116,Z4442,Z1116,Z1116⟩,⟨Z1823,Z5247,Z1823,Z1823⟩,⟨Z2522,Z6803,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3672,Z194,Z194⟩,⟨(R (R Z1252 u72 72) u84 84),Z4652,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2036,Z5438,Z2036,Z2036⟩,⟨Z2756,Z7054,Z2756,Z2756⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z3980 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1409,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1409,Z1409⟩,⟨Z2235,(R Z5684 u103 103),Z2235,Z2235⟩,⟨Z2969,Z7347,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4167,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z5982,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3082,Z7583,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z4506,Z1140,Z1140⟩,⟨Z1842,(R Z5289 u103 103),Z1842,Z1842⟩,⟨Z2575,(R Z6829 u98 98),Z2575,Z2575⟩⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,⟨Z1329,Z4698,Z1329,Z1329⟩,⟨(R Z2082 u72 72),Z5527,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2778,Z7177,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4004 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1426,(R (R Z4807 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u12 Z2252 12),Z5718,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2992,(R Z7379 u119 119),Z2992,Z2992⟩⟩,⟨⟨(R Z930 u84 84),Z4226,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6266,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,(R Z7643 u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1170,Z4538,Z1170,Z1170⟩,⟨(R u109 Z1906 109),(R Z5352 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,(R (R Z4755 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2158,Z5601,Z2158,Z2158⟩,⟨Z2843,Z7239,Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4026 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,Z5769,Z2279,Z2279⟩,⟨(R u127 Z3026 127),(R Z7512 u98 98),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z991,(R Z4270 u84 84),Z991,Z991⟩,⟨(R u80 Z1649 80),(R (R Z4898 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2468 80),(R Z6534 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3279 64),(R Z7695 u98 98),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,Z4599,Z1206,Z1206⟩,⟨(R Z1976 u98 98),(R Z5379 u84 84),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2678 u84 84),Z6888,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u12 Z473 12),Z3852,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1388,(R (R Z4773 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2198,Z5647,Z2198,Z2198⟩,⟨(R (R Z2891 u119 119) u128 128),Z7312,(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4122,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z5832 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3057 64),Z7540,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1007,Z4359,Z1007,Z1007⟩,⟨Z1770,(R Z5169 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6769 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7735 u98 98),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z7798,(R u65 Z21 65)⟩,⟨Z1121,Z4462,Z1121,Z1121⟩,⟨Z1827,Z5254,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6809,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),Z4662,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,Z5459,Z2044,Z2044⟩,⟨Z2763,Z7061,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1413,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1413,Z1413⟩,⟨Z2239,Z5691,Z2239,Z2239⟩,⟨Z2976,(R Z7353 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6107,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z7605,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,Z4519,Z1145,Z1145⟩,⟨Z1853,Z5299,Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3741,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,Z4703,Z1337,Z1337⟩,⟨(R u109 Z2110 109),Z5538,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,Z7203,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4010 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1432 12),(R (R Z4811 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2257 12),Z5723,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2996,Z7493,Z2996,Z2996⟩⟩,⟨⟨Z936,Z4234,Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4883 u8 8) u72 72),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7653,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1179,Z4543,Z1179,Z1179⟩,⟨Z1943,(R Z5359 u84 84),Z1943,Z1943⟩,⟨Z2649,Z6856,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R (R Z4759 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2166,Z5606,Z2166,Z2166⟩,⟨(R u64 Z2854 64),(R Z7248 u98 98),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4030 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2290 u76 76),Z5783,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u127 Z3032 127),Z7516,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z995,(R Z4288 u84 84),Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2479 80),Z6641,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3283 64),Z7700,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨Z1214,(R Z4623 u103 103),Z1214,Z1214⟩,⟨Z1987,(R Z5387 u84 84),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6948,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨Z1392,(R (R Z4777 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2211,Z5656,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z7321,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,Z4135,Z750,Z750⟩,⟨(R u29 Z1502 29),(R (R Z4846 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5848,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,Z7544,Z3061,Z3061⟩⟩,⟨⟨(R u29 Z1044 29),Z4379,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5201 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6773,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7742 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7823 u119 119),(R u65 Z25 65)⟩,⟨Z1127,Z4490,Z1127,Z1127⟩,⟨Z1831,Z5264,Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6815,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨(R u93 Z1293 93),Z4675,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z5476,Z2068,Z2068⟩,⟨Z2770,Z7095,Z2770,Z2770⟩⟩,⟨⟨Z538,(R (R Z3992 u8 8) u72 72),Z538,Z538⟩,⟨Z1417,(R (R Z4799 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2244,Z5702,Z2244,Z2244⟩,⟨Z2983,Z7362,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4203,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z4869 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6206,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3099 u128 128),Z7618,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1149,Z4526,Z1149,Z1149⟩,⟨(R Z1865 u98 98),(R Z5316 u84 84),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2589 49),(R Z6840 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z316,Z3760,Z316,Z316⟩,⟨Z1347,Z4712,Z1347,Z1347⟩,⟨Z2136,(R Z5563 u103 103),Z2136,Z2136⟩,⟨Z2791,Z7210,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4015 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1446,(R (R Z4816 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u12 Z2261 12),Z5739,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3009,Z7498,Z3009,Z3009⟩⟩,⟨⟨Z962,Z4243,Z962,Z962⟩,⟨Z1606,(R (R Z4887 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z6370,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7670,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u119 119),Z4548,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1953,(R Z5369 u84 84),Z1953,Z1953⟩,⟨Z2653,Z6863,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4764 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2183 u98 98),Z5615,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2860 64),(R Z7255 u98 98),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4035 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),Z5797,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 Z3038 127),(R Z7522 u98 98),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z999,(R Z4300 u84 84),Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5117,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6752,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,Z7709,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3642,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1229,(R Z4632 u103 103),Z1229,Z1229⟩,⟨Z1999,(R Z5404 u84 84),Z1999,Z1999⟩,⟨(R (R Z2731 u119 119) u125 125),(R Z6955 u119 119),(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,⟨Z1396,(R (R Z4781 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨(R Z2942 u125 125),Z7334,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z759 80),Z4143,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5860,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3066,Z7567,Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1077 93),Z4403,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z6794,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3363,(R Z7749 u98 98),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6822,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3716,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1322,Z4684,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),Z5490,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2774,Z7152,Z2774,Z2774⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3998 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z4803 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2248,Z5710,Z2248,Z2248⟩,⟨Z2988,Z7371,Z2988,Z2988⟩⟩,⟨⟨Z905,Z4211,Z905,Z905⟩,⟨(R u29 Z1565 29),(R (R Z4873 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6250,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z7637,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z4532,Z1158,Z1158⟩,⟨Z1869,(R Z5342 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z6845 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3767,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,Z4722,Z1353,Z1353⟩,⟨Z2152,Z5593,Z2152,Z2152⟩,⟨(R Z2809 u63 63),Z7227,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4820 u8 8) u72 72),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2271,Z5747,Z2271,Z2271⟩,⟨(R Z3022 u63 63),Z7505,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4258 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z4892 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u64 Z2441 64),Z6499,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3275 64),(R Z7690 u98 98),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z4576,Z1201,Z1201⟩,⟨(R Z1972 u98 98),(R Z5375 u84 84),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2671,Z6869,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z462 12),Z3843,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1383,(R (R Z4769 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2188 u98 98),Z5633,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2885,Z7266,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4040 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1489 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z5812,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,(R Z7528 u98 98),Z3049,Z3049⟩⟩,⟨⟨Z1003,Z4326,Z1003,Z1003⟩,⟨Z1734,Z5141,Z1734,Z1734⟩,⟨(R u49 Z2499 49),Z6757,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3649,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4642 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2031,(R Z5413 u84 84),Z2031,Z2031⟩,⟨Z2749,Z6971,Z2749,Z2749⟩⟩,⟨⟨(R Z507 u76 76),Z3887,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1404,Z1404⟩,⟨Z2223,Z5674,Z2223,Z2223⟩,⟨Z2962,Z7341,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z813 80),Z4156,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z5869,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3071 64),Z7575,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z1095,Z4422,Z1095,Z1095⟩,⟨Z1819,Z5236,Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,Z7770,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7778 u119 119),(R u1 Z18 1)⟩,⟨Z1117,Z4455,Z1117,Z1117⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6806,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4655,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2038,Z5454,Z2038,Z2038⟩,⟨Z2757,Z7055,Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z3982 u8 8) u72 72),Z512,Z512⟩,⟨Z1410,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1410,Z1410⟩,⟨Z2236,(R Z5685 u103 103),Z2236,Z2236⟩,⟨Z2970,Z7348,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4171,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z5990 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3086,(R Z7588 u98 98),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨Z1142,Z4507,Z1142,Z1142⟩,⟨Z1850,(R Z5290 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3735,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,Z4699,Z1330,Z1330⟩,⟨Z2083,Z5529,Z2083,Z2083⟩,⟨Z2780,Z7179,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4006 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1427 12),(R (R Z4808 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2253,Z5720,Z2253,Z2253⟩,⟨Z2993,Z7380,Z2993,Z2993⟩⟩,⟨⟨(R Z931 u84 84),Z4227,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2384 45),Z6267,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3202,(R Z7645 u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,Z4539,Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5353 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z6851,Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3799,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,(R (R Z4756 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2159,Z5603,Z2159,Z2159⟩,⟨(R u64 Z2845 64),Z7240,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4027 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2280,Z5770,Z2280,Z2280⟩,⟨Z3029,Z7513,Z3029,Z3029⟩⟩,⟨⟨Z992,(R Z4272 u84 84),Z992,Z992⟩,⟨(R Z1654 u128 128),(R (R Z4899 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2470 80),(R Z6542 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3280 64),Z7697,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1208,Z4603,Z1208,Z1208⟩,⟨Z1978,(R Z5380 u84 84),Z1978,Z1978⟩,⟨(R Z2679 u84 84),Z6910,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u12 Z475 12),Z3854,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1389,(R (R Z4774 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2206,Z5653,Z2206,Z2206⟩,⟨(R Z2892 u128 128),Z7313,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4123,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4843 u8 8) u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2315 109),(R Z5835 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3058 64),Z7541,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1008,Z4370,Z1008,Z1008⟩,⟨Z1782,Z5174,Z1782,Z1782⟩,⟨(R u113 Z2507 113),Z6770,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7738 u98 98),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7799 u119 119),(R u65 Z22 65)⟩,⟨Z1122,Z4470,Z1122,Z1122⟩,⟨Z1828,Z5255,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4663,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z5460,Z2047,Z2047⟩,⟨Z2764,Z7083,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1414,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1414,Z1414⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨Z2978,(R Z7354 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4190 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,Z7613,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z4522 u103 103),Z1146,Z1146⟩,⟨Z1854,Z5307,Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z6834,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨Z1343,Z4704,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5539,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,Z7204,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4011 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1433 12),(R (R Z4813 u8 8) u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u12 Z2258 12),(R Z5729 u103 103),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2997,Z7494,Z2997,Z2997⟩⟩,⟨⟨Z941,Z4235,Z941,Z941⟩,⟨(R u93 Z1593 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),Z6354,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7667,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z4544,Z1180,Z1180⟩,⟨Z1945,(R Z5360 u84 84),Z1945,Z1945⟩,⟨Z2650,Z6857,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R (R Z4761 u8 8) u72 72),Z1363,Z1363⟩,⟨Z2174,Z5610,Z2174,Z2174⟩,⟨(R u64 Z2855 64),(R Z7249 u98 98),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z671,(R (R Z4031 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u76 76),Z5784,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3034,Z7517,Z3034,Z3034⟩⟩,⟨⟨Z996,(R Z4292 u84 84),Z996,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5070,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u128 128),Z6736,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3284 64),Z7702,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z1216,(R Z4626 u103 103),Z1216,Z1216⟩,⟨Z1990,(R (R Z5392 u84 84) u103 103),Z1990,Z1990⟩,⟨(R u49 Z2687 49),Z6950,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,⟨Z1393,(R (R Z4778 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z7324,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4138,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R (R Z4847 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z5850,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3063 64),Z7547,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z4383,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1801,(R Z5205 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2511 113),Z6774,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,(R Z7743 u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,Z7824,(R u65 Z26 65)⟩,⟨Z1131,Z4491,Z1131,Z1131⟩,⟨Z1832,Z5265,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6818,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z257,Z3710,Z257,Z257⟩,⟨Z1304,Z4676,Z1304,Z1304⟩,⟨Z2070,Z5477,Z2070,Z2070⟩,⟨Z2771,Z7096,Z2771,Z2771⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3994 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1418,(R (R Z4800 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2245,Z5703,Z2245,Z2245⟩,⟨Z2984,Z7363,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4206,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6238,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),(R Z7633 u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1151,Z4527,Z1151,Z1151⟩,⟨(R Z1866 u98 98),(R Z5323 u84 84),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2590 49),(R Z6841 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨Z1348,Z4714,Z1348,Z1348⟩,⟨Z2145,Z5569,Z2145,Z2145⟩,⟨Z2797,Z7215,Z2797,Z2797⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4016 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1452,(R (R Z4817 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u12 Z2262 12),Z5743,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3015,Z7501,Z3015,Z3015⟩⟩,⟨⟨Z980,Z4246,Z980,Z980⟩,⟨(R u64 Z1624 64),(R (R Z4889 u8 8) u72 72),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6371,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7671,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u119 119),(R Z4558 u103 103),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1960,(R Z5370 u84 84),Z1960,Z1960⟩,⟨Z2660,Z6864,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z4765 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2184 u98 98),Z5620,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2878,Z7257,Z2878,Z2878⟩⟩,⟨⟨Z696,(R (R Z4036 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1485 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5798,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3042 127),(R Z7523 u98 98),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z1000,(R Z4304 u84 84),Z1000,Z1000⟩,⟨Z1723,Z5127,Z1723,Z1723⟩,⟨(R u49 Z2494 49),(R Z6754 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3644,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1231,(R Z4635 u103 103),Z1231,Z1231⟩,⟨Z2001,(R Z5405 u84 84),Z2001,Z2001⟩,⟨Z2734,Z6959,Z2734,Z2734⟩⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,⟨Z1400,(R (R Z4782 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2219,Z5668,Z2219,Z2219⟩,⟨Z2946,Z7336,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,⟨(R u29 Z1507 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨Z3067,Z7569,Z3067,Z3067⟩⟩,⟨⟨(R u93 Z1082 93),Z4414,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5224,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6795,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R (R Z7750 u98 98) u119 119),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z4498,Z1135,Z1135⟩,⟨Z1836,Z5281,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6823,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z3718,Z282,Z282⟩,⟨Z1323,Z4686,Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),Z5499,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2775,Z7153,Z2775,Z2775⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4000 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1423 12),(R (R Z4804 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2249 12),Z5713,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2989,(R Z7373 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z906,Z4215,Z906,Z906⟩,⟨(R u29 Z1567 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),Z6258,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3169 64),Z7638,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z4534,Z1160,Z1160⟩,⟨(R Z1870 u98 98),(R Z5347 u84 84),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2605 113),(R Z6846 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨Z1354,Z4723,Z1354,Z1354⟩,⟨Z2154,Z5594,Z2154,Z2154⟩,⟨Z2810,Z7231,Z2810,Z2810⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4022 u8 8) u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4821 u8 8) u72 72),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2273,Z5748,Z2273,Z2273⟩,⟨Z3023,Z7506,Z3023,Z3023⟩⟩,⟨⟨(R Z986 u84 84),(R Z4260 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1643,(R (R Z4894 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u64 Z2443 64),Z6506,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3276 64),(R Z7691 u98 98),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,Z4580,Z1202,Z1202⟩,⟨(R Z1973 u98 98),(R Z5376 u84 84),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2675,Z6875,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z463 12),Z3847,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1384,(R (R Z4770 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2189,Z5634,Z2189,Z2189⟩,⟨(R (R Z2887 u119 119) u128 128),Z7275,(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z714,(R (R Z4042 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1490 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5814,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,Z7531,Z3052,Z3052⟩⟩,⟨⟨Z1004,Z4347,Z1004,Z1004⟩,⟨Z1735,Z5145,Z1735,Z1735⟩,⟨(R u49 Z2500 49),Z6758,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3327,Z7724,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3651,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1249 u84 84),(R Z4643 u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2032,(R Z5415 u84 84),Z2032,Z2032⟩,⟨Z2750,Z6986,Z2750,Z2750⟩⟩,⟨⟨(R Z508 u76 76),Z3889,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1406,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1406,Z1406⟩,⟨Z2224,Z5676,Z2224,Z2224⟩,⟨Z2965,(R Z7343 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z819 80),(R Z4159 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z5966,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3072,Z7576,Z3072,Z3072⟩⟩,⟨⟨Z1096,Z4430,Z1096,Z1096⟩,⟨Z1820,Z5243,Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3427,Z7771,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25991 ok25991)
