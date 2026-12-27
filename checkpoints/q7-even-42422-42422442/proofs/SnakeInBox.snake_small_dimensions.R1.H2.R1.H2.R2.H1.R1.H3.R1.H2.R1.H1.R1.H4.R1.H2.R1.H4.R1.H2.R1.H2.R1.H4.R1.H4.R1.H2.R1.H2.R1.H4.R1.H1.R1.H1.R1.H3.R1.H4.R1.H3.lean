import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s38893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089211) (lf 1153030365788028942) (lf 57349)) (node (lf 123155906789520) (lf 13423370312) (lf 123155906789520) (lf 123155906789520)) (node (lf 614467) (lf 123156845821996) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 891797947766325260) (lf 2089183) (lf 2089183))) (node (node (lf 1122313) (lf 3227913) (lf 1153049062452035672) (lf 1122313)) (node (lf 1044936279962468488) (lf 918841538044854318) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 16107962464) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 882790749182656534) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 3547567) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12148170899) (lf 1144052856904466556) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069563076752) (lf 9371846801737359360040) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8855504637150434525356) (lf 1071964473856475204) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848892909928580) (lf 3162487) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 7527136352371890192400) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 1135039059707527222) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 1130538762775740532) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 1153022670817132582) (lf 1204357)) (node (lf 15369347205) (lf 17046683683) (lf 15369347205) (lf 15369347205)) (node (lf 125907571875973) (lf 105565196386356) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 698140415144149006) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532865973856059404) (lf 900827140743299136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 42336231399437) (lf 7822320292945868685340) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 140747555692566) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 3391821) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 139647641436176) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 7527082324569524437036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058031) (lf 1062958374113345606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 94568469331996) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 9371909876321398472788) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390070) (lf 8560036922513145774088) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 9463472261) (lf 141304359002337) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 127005338443943) (lf 918841536971112478) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130533258372415502) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3162407) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810447) (lf 954875276826345507) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 1080962877219045406) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1098969578946330662) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258007) (lf 7084306408210998558736) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 7822230230848925761582) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194345) (lf 1071975468972752984) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302683) (lf 900827137522073616) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 98966650126366) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 747682759421771784) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 8707754990291166740488) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 9076770969544670511172) (lf 2617368583)) (node (lf 31338833174537) (lf 1134999473395925027) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3424565) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154452497) (lf 1135023667417153620) (lf 3154452497) (lf 3154452497)) (node (lf 1843405) (lf 7379481348182792060968) (lf 1843405) (lf 1843405)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7084333429808762830864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 9298077843139431333934) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 13087604776) (lf 12819095703) (lf 12819095703)) (node (lf 17114341567) (lf 109962437656616) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 1098963530357309448) (lf 16980353229) (lf 16980353229)) (node (lf 16443580601) (lf 1152999579327774732) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 548869) (lf 68727329366109) (lf 1153022669609173012) (lf 548869)) (node (lf 123158188490896) (lf 14227767363) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1044920335097200652) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205138888510980100) (lf 3195149) (lf 1153055659521900632) (lf 9740205138888510980100)) (node (lf 7181033515) (lf 131953072824366) (lf 7181033515) (lf 7181033515)) (node (lf 14564270217) (lf 17047617662) (lf 14564270217) (lf 14564270217)) (node (lf 15638257831) (lf 972862741730230294) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 3260741) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 94567664025616) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9371900844932887904296) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1107993270875504708) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 3309943) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 9371810759746200797200) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 9371909865326282195008) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547829) (lf 7969624018563054534664) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 7969885243834116915238) (lf 1597575)) (node (lf 125355869667460) (lf 878294296783290396) (lf 125355869667460) (lf 125355869667460)) (node (lf 8412670172896167502018) (lf 117659824472116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 828747553117241358) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3375389) (lf 1138699) (lf 1138699)) (node (lf 15906218125) (lf 131954483134528) (lf 15906218125) (lf 15906218125)) (node (lf 12249124496039062568972) (lf 9298113862040845713436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257865) (lf 882796796832153638) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 9297861653864642740240) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 1080969475228434476) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718443) (lf 1098987171132375110) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 105563585773596) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 137997836312584) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 7969822176946659196936) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 17249067201) (lf 9076861034940148318264) (lf 10000375941)) (node (lf 100617059360903) (lf 1134993975838007326) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 116561118134336) (lf 15503777927) (lf 15503777927)) (node (lf 1089999768121016514) (lf 1130537656418992142) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 81000833945388945089052676) (lf 3309863) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 963882483530252364) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663119) (lf 9371900839435329765406) (lf 1663119) (lf 1663119)) (node (lf 15906726091) (lf 140754334040102) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1080956279209656336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 8264961095818015064110) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248952553) (lf 1130538760896692312) (lf 17248952553) (lf 17248952553))) (node (node (lf 10478164998020038606868) (lf 963877532305375248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 112160789856286) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 882790748243132424) (lf 6241820749) (lf 6241820749)) (node (lf 16577896665) (lf 8781623031379431981064) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4765048839) (lf 3260675) (lf 9076861041537218084932) (lf 4765048839)) (node (lf 7046897705) (lf 878307491996762156) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 16107798604) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 1130531059751780372) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 3277113) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362444817) (lf 131955757334595) (lf 4362444817) (lf 4362444817)) (node (lf 1974473) (lf 7084369471799921393704) (lf 1974473) (lf 1974473)) (node (lf 130307900154029) (lf 140749837656120) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 3309933) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 7895990169053459496976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1135039059170656302) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1099008061853302892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 11677491246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 123156577386536) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 140747891343368) (lf 1826911) (lf 1826911)) (node (lf 17248755897) (lf 1153030365653811212) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 548871) (lf 14020088513050138345532) (lf 1153051256911921172) (lf 548871)) (node (lf 12148121769) (lf 15033172003) (lf 12148121769) (lf 12148121769)) (node (lf 55531042086981) (lf 112161863598126) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818520) (lf 1071941932861472780) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9740205152083120300036) (lf 3244303) (lf 1153056760375722092) (lf 9740205152083120300036)) (node (lf 15772000427) (lf 963869282075697204) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 7895963154052764991516) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781959) (lf 1062934734277804054) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3211591) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 105562780467216) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1080987067146305576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1648378493627318318) (lf 140750642700356) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836371463) (lf 3219847) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 9298077826646756917264) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 1135039060915486792) (lf 14564384969) (lf 14564384969)) (node (lf 139104664330421) (lf 7305550239107557474312) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 873778601320824964) (lf 141304358953199) (lf 1153040263003439142) (lf 873778601320824964)) (node (lf 30239724216359) (lf 900827138327379996) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 139650057355316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942147) (lf 891790796242771982) (lf 942147) (lf 942147))) (node (node (lf 9597722763) (lf 3490077) (lf 9597722763) (lf 9597722763)) (node (lf 3154468879) (lf 918844288233209928) (lf 3154468879) (lf 3154468879)) (node (lf 13758980293) (lf 6715371534432717832222) (lf 13758980293) (lf 13758980293)) (node (lf 15638241481) (lf 972868789379727398) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 3539287) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 7379409277394614468624) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 7822338316140471222316) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 140750776483867) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851410) (lf 9664225296) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 117658213859356) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 698134917183275016) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 7969876220142187741192) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 17249050865) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 1035927981531660455) (lf 878307491728326696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964805) (lf 138551351017536) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 140754333843470) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3457325) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 1135019264605519939) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958111) (lf 1135039058096914462) (lf 1958111) (lf 1958111)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 7084324422609508073488) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 7379562416274619760686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679219) (lf 140754334449752) (lf 7852679219) (lf 7852679219))) (node (node (lf 14832345237) (lf 1135014318145765392) (lf 14832345237) (lf 14832345237)) (node (lf 4228309023) (lf 16107421726) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 972862740790706184) (lf 6241755165) (lf 6241755165)) (node (lf 17249001657) (lf 9003056017858387312648) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 9002983994349209714758) (lf 13355786375)) (node (lf 11342766217) (lf 954857684640227372) (lf 11342766217) (lf 11342766217)) (node (lf 15638012103) (lf 123159530176596) (lf 15638012103) (lf 15638012103)) (node (lf 7986815079) (lf 1098963531162615828) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369119578441187344) (lf 131956428505123) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1974417) (lf 9371765736944066543656) (lf 1974417) (lf 1974417)) (node (lf 139104396091565) (lf 1130512371275055172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 6715425569931664982032) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 1080963978207084596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724904574675183108148) (lf 1108015258960576620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12953313425) (lf 13087703092) (lf 12953313425) (lf 12953313425)) (node (lf 4362592313) (lf 95669054717996) (lf 4362592313) (lf 4362592313)) (node (lf 8523604055) (lf 1130484879725854732) (lf 8523604055) (lf 8523604055)) (node (lf 1153056760913395896) (lf 8560036925811680657422) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 548883) (lf 9445872513900345131228) (lf 1153040261929697302) (lf 548883)) (node (lf 15369412777) (lf 1966147) (lf 15369412777) (lf 15369412777)) (node (lf 97926681079912863791333380) (lf 16107552814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 1107970729880502284) (lf 17248821465) (lf 17248821465))) (node (node (lf 110512261111941) (lf 3424531) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 900827140072210486) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 9371720694350722990108) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1130537656955863062) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3342663) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 117657408552976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 7084333445201925619756) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 1130522267014070342) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558540946620442) (lf 1135039057157390352) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 9371900864724097204300) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 1153002877594271752) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630585349) (lf 9445881521099197104318) (lf 7969876246530466807864) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 878296495940796446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 116560447045686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 1130522263255973902) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3440927) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 131954817695779) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 9371702681051725103134) (lf 15906480325) (lf 15906480325)) (node (lf 16175145129) (lf 1062940781927301158) (lf 16175145129) (lf 16175145129))) (node (node (lf 9731956877) (lf 3391835) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 6346436645261274316816) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1080981569856520236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1044953871208480856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 878296495001272336) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 139648446742556) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 698139315229851656) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 9002893888271801679880) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543577607) (lf 141304224555201) (lf 9076689904751377694788) (lf 1543577607)) (node (lf 1384489) (lf 963877533915988008) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 117661166649416) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130504671472320532) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3309873) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485289) (lf 963886881576763476) (lf 3154485289) (lf 3154485289)) (node (lf 14966907023) (lf 7527046293573482151976) (lf 14966907023) (lf 14966907023)) (node (lf 68726792429645) (lf 1130531062167699512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3211625) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 1080958478232944656) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 7822320302841473335342) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 10603487262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 95668786282536) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 1062934733338279944) (lf 15101304989) (lf 15101304989)) (node (lf 17248985321) (lf 1153051256106614792) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1153049061244076102) (lf 11208417415)) (node (lf 128104447402121) (lf 878307492130979886) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 140754333892628) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3408193) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691421747) (lf 138554572242979) (lf 3691421747) (lf 3691421747)) (node (lf 16175079629) (lf 7896107275837910876200) (lf 16175079629) (lf 16175079629)) (node (lf 130307497500845) (lf 1044942876092203076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 3195253) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937314856) (lf 7379517363785671557136) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9076798001593970114710) (lf 9372080995515052818484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 1130537662861443182) (lf 16443662517) (lf 16443662517))) (node (node (lf 15100780689) (lf 12885426211) (lf 15100780689) (lf 15100780689)) (node (lf 17248559289) (lf 109962706092076) (lf 17248559289) (lf 17248559289)) (node (lf 17114603743) (lf 1130494775330652172) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 7305793436785970806798) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90117) (lf 2056435) (lf 1153040261392826382) (lf 90117)) (node (lf 123158188507292) (lf 13690830915) (lf 123158188507292) (lf 123158188507292)) (node (lf 680003) (lf 16107536428) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 1130512367516958732) (lf 1826975) (lf 1826975))) (node (node (lf 40133315338247) (lf 3260681) (lf 9076861052532334362712) (lf 40133315338247)) (node (lf 1400875) (lf 954858784151855150) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 138553498501216) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 1130511268676403222) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308936883) (lf 85771570872336) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1080976072029863976) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1130534361507938372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248530) (lf 3211639) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 7822284257551779889168) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 1080973874617188416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549845) (lf 140753864188020) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597573) (lf 2089087) (lf 7305793449980110340134) (lf 1597573)) (node (lf 15369412741) (lf 17046683715) (lf 15369412741) (lf 15369412741)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1130485979371716622) (lf 876645) (lf 876645))) (node (node (lf 900812293645844612) (lf 3277079) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611234445) (lf 963875879145463872) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 7822338307344378200092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 140754333909014) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 11745222791) (lf 3440973) (lf 11745222791) (lf 11745222791)) (node (lf 12148170901) (lf 6420169578360718196752) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632852) (lf 1080962878158569516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114734831) (lf 1130533262130511942) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 95667980976156) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1135039061720793172) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 1153012773199069192) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000343173) (lf 141304359002305) (lf 1153030368606601272) (lf 10000343173)) (node (lf 100616656707719) (lf 963857187447791646) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 139650191573046) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3211559) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637770711055) (lf 954875276826345539) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 7896107270340352737310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940489) (lf 3473761) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 7379454313390888255504) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1080962878292787246) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952559) (lf 1130534362850115672) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269907) (lf 954842291477438480) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 100066161770526) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1130494775062216712) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 8781541966586139164680) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 1153040265016705092) (lf 4764852231)) (node (lf 57728185999399) (lf 1144006672784883747) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 116561923440716) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 972862741596012564) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3424567) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461201) (lf 1144030862041055299) (lf 4362461201) (lf 4362461201)) (node (lf 1974477) (lf 1080959579355201576) (lf 1974477) (lf 1974477)) (node (lf 132507057873069) (lf 1130537659237564472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465171) (lf 3178861) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 7379481334988652527632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1080980470479093806) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 140754334580840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579351) (lf 11543273516) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 112161460944936) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1130537656016338952) (lf 14832738461) (lf 14832738461)) (node (lf 16443449529) (lf 1153012773467504652) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 90119) (lf 68727329366077) (lf 7969876226739257507860) (lf 90119)) (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1130531059214909452) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605864921497911300) (lf 3244301) (lf 9076861061328427384936) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 131954482987054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012041) (lf 139654889193596) (lf 15638012041) (lf 15638012041)) (node (lf 16577847527) (lf 1130522263792844822) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 3293509) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089971177462849682) (lf 95667175669776) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309215443) (lf 1080981569588084776) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 1130538759554515012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 3342711) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 7896107262643771342864) (lf 12416622761) (lf 12416622761)) (node (lf 119311441764553) (lf 7896161336625625464904) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443416757) (lf 1152998479547695112) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 1153030367398641702) (lf 1204363)) (node (lf 125356406538372) (lf 878296495806578716) (lf 125356406538372) (lf 125356406538372)) (node (lf 7822338331541218279556) (lf 123157382692916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1130504671069667342) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3391773) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303820) (lf 1135012667535679552) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124504285601153036) (lf 9371900838335818137628) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257833) (lf 1130511269750145062) (lf 15638257833) (lf 15638257833))) (node (node (lf 9346855575561) (lf 3359063) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 9371648630159615164432) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 9371810775139363586092) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1130537660177088582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 3539327) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 109961632350236) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 138001863180315) (lf 1827027) (lf 1827027)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1155205) (lf 141304358904033) (lf 1153051259327840312) (lf 1155205)) (node (lf 127005875364007) (lf 1135014319085289502) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 117660629778496) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 1130538755930636302) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3326247) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 1008918473160097859) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827015) (lf 1080981568916996126) (lf 1827015) (lf 1827015)) (node (lf 15906726059) (lf 882806692436803640) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9371702673355143708688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 1080963977804431406) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837160) (lf 140751984590875) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164998020038606860) (lf 1008913528579162128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 116558836432926) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 1130511267736879112) (lf 8389369941) (lf 8389369941)) (node (lf 16577896633) (lf 1153040260990173192) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 1153051260133146692) (lf 9597689991)) (node (lf 7046766601) (lf 900827139401121836) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 138552156323916) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 1062934734143586324) (lf 1876165) (lf 1876165))) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362412049) (lf 131955758227542) (lf 4362412049) (lf 4362412049)) (node (lf 1646737) (lf 7379517376979811090472) (lf 1646737) (lf 1646737)) (node (lf 139104396091621) (lf 140754334187576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1080959577744588816) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1144046258425413678) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724936101522781798484) (lf 1130537662727225452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671595665) (lf 13087653934) (lf 10671595665) (lf 10671595665)) (node (lf 17114325167) (lf 16107503656) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 140754333794312) (lf 6510338135) (lf 6510338135)) (node (lf 15638143161) (lf 1153040261258608652) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 155659) (lf 114852565098911132447113276) (lf 1153022669743390742) (lf 155659)) (node (lf 11611218053) (lf 15033172035) (lf 11611218053) (lf 11611218053)) (node (lf 46734412128261) (lf 116559910174766) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556802136) (lf 1130534357749841932) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 92918464454791) (lf 3293455) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 1008905279020490804) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 1080956280014962716) (lf 1679563) (lf 1679563)) (node (lf 16577781927) (lf 1130533258909286422) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3227975) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412501) (lf 109960827043856) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1135039058768003112) (lf 1744981) (lf 1744981)) (node (lf 1648386740300103726) (lf 140754334285892) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 7896161305839299887120) (lf 1007677) (lf 1007677)) (node (lf 15101272277) (lf 1144046260170244168) (lf 15101272277) (lf 15101272277)) (node (lf 9298262528114529304756) (lf 7969633025762309292040) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 1153049059096592422) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 918841536836894748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 891797947900542990) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3522845) (lf 13624254603) (lf 13624254603)) (node (lf 7449468971) (lf 954873085252239432) (lf 7449468971) (lf 7449468971)) (node (lf 13758980237) (lf 7379454321087469649950) (lf 13758980237) (lf 13758980237)) (node (lf 15638241449) (lf 1130522264866586662) (lf 15638241449) (lf 15638241449))) (node (node (lf 1224988445433233416) (lf 3211609) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 7822131135164449013776) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1080976072298299436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040911023) (lf 140750777180230) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 13087408144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 123155772080156) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130480481410842632) (lf 1728715) (lf 1728715)) (node (lf 16577781975) (lf 8560172030501967134728) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1613957) (lf 17249050849) (lf 8560181070686570725444) (lf 1613957)) (node (lf 1035923583082487942) (lf 900812289282998307) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259987013) (lf 139650862661696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130485979774369812) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3178801) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 1135019269370642508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958031) (lf 6420241649148895789096) (lf 1958031) (lf 1958031)) (node (lf 1941613) (lf 972878684984377400) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7379472327789397770256) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 7527136368864564609070) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345229) (lf 1144021517400522768) (lf 14832345229) (lf 14832345229)) (node (lf 8523341879) (lf 138549069316126) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1130522262853320712) (lf 8389369885) (lf 8389369885)) (node (lf 16577798361) (lf 9076842994153359736840) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 9076770970644182138950) (lf 10134610055)) (node (lf 15637749927) (lf 131952938606636) (lf 15637749927) (lf 15637749927)) (node (lf 13490512009) (lf 16107864148) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 1130537656821645332) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3522875) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474180087824) (lf 131956428505155) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 15101173961) (lf 7379562412976084877352) (lf 15101173961) (lf 15101173961)) (node (lf 132507057627309) (lf 972885277557686299) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616424) (lf 7084360451406527102992) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798002144061571222) (lf 7822338320538517733428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101521842143284) (lf 1130538762238869612) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15100797073) (lf 12214255651) (lf 15100797073) (lf 15100797073)) (node (lf 1441187619047702584) (lf 98967589650476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 698140415009931276) (lf 6376054815) (lf 6376054815)) (node (lf 1108019664322756792) (lf 1153012773601722382) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153060609606975724) (lf 9076861016248450646038) (lf 77978150488493595035746308)) (node (lf 15369314437) (lf 1966275) (lf 15369314437) (lf 15369314437)) (node (lf 97926681115941660810297348) (lf 138550143057966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843417) (lf 140747891376140) (lf 1843417) (lf 1843417))) (node (node (lf 110512261177481) (lf 3195157) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315234859) (lf 918841538581725238) (lf 7315234859) (lf 7315234859)) (node (lf 1663115) (lf 1080959578549895196) (lf 1663115) (lf 1663115)) (node (lf 1621353597059760200) (lf 1107970730551590934) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480971) (lf 3457353) (lf 10671480971) (lf 10671480971)) (node (lf 11363716799950764785684) (lf 123154966773776) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610133) (lf 7527055302971760164908) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 1044943972181000219) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965446) (lf 3473789) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564851) (lf 9372080975723843518480) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 9298122895628379537484) (lf 761931) (lf 761931)) (node (lf 69826975162455) (lf 1153003977105915912) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 783713201077731358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3473695) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449468943) (lf 131954818703432) (lf 7449468943) (lf 7449468943)) (node (lf 13758931085) (lf 7084324430306089467934) (lf 13758931085) (lf 13758931085)) (node (lf 132506789159081) (lf 1130533259983028262) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956873) (lf 3318163) (lf 9731956873) (lf 9731956873)) (node (lf 31339772698647) (lf 6420223621556246741008) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1135039059036438572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1130531064315183192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 878301992559493136) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 92369580261406) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1130484879457419272) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 1153029265873731592) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617319431) (lf 17248952545) (lf 1153030369411907652) (lf 2617319431)) (node (lf 3825541159) (lf 1008898681950502947) (lf 3825541159) (lf 3825541159)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 882790749048438804) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3195187) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461229) (lf 1008922871206674499) (lf 4362461229) (lf 4362461229)) (node (lf 16040648847) (lf 1080958479843557416) (lf 16040648847) (lf 16040648847)) (node (lf 68726792429613) (lf 1062950677531951160) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 3228009) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9297933711458680799248) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 7896107279136445759534) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 1099005862830047336) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 10603749406) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 98967321215016) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1130533257969762312) (lf 14832804045) (lf 14832804045)) (node (lf 17248985305) (lf 1153052355618258952) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 9076861042636729712710) (lf 13355901063)) (node (lf 12416524425) (lf 900815587817930787) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 16107880534) (lf 14564270277) (lf 14564270277)) (node (lf 7449927719) (lf 747682760361295894) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 3440961) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691405331) (lf 138554572243011) (lf 3691405331) (lf 3691405331)) (node (lf 16174915729) (lf 8265042157312772997160) (lf 16174915729) (lf 16174915729)) (node (lf 139104127393965) (lf 1130531062973005892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 3277173) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 7822239221555506102288) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1080973873946099766) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 1108016360619688046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075613) (lf 12885450816) (lf 15101075613) (lf 15101075613)) (node (lf 140750441922744) (lf 112161729380396) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827031) (lf 828747552983023628) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 8560172033800502018062) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155653) (lf 2056427) (lf 9076861011850404134926) (lf 155653)) (node (lf 1008911880251736208) (lf 13691805772) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 972862741059141644) (lf 17114587295) (lf 17114587295))) (node (node (lf 40134926016521) (lf 3293449) (lf 1153051261475323992) (lf 40134926016521)) (node (lf 3154485291) (lf 963865983540813870) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 139653010145376) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 891797948437413910) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879765196810) (lf 3195205) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12282388627) (lf 86871082516496) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7896161319033439420456) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 1098986071620747332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639145) (lf 1080969473349386256) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054346977364) (lf 9298077853035035983936) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980549813) (lf 140754334679156) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1138823) (lf 69826975227999) (lf 7969876236634862157862) (lf 1138823)) (node (lf 98967590600836) (lf 17047249022) (lf 98967590600836) (lf 98967590600836)) (node (lf 117111747289221) (lf 112162266251316) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 747682759824424974) (lf 942181) (lf 942181))) (node (node (lf 900812294115631238) (lf 3293463) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906218155) (lf 1008911876090257472) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285601153092) (lf 9298077833243826683932) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1621353596925313064) (lf 828753601303609382) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 11745353871) (lf 3457357) (lf 11745353871) (lf 11745353871)) (node (lf 16443154611) (lf 7084252365015470014480) (lf 16443154611) (lf 16443154611)) (node (lf 119311307530437) (lf 9297978762848117375020) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735727) (lf 1071965573368102982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 3408255) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 98966515908636) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 9372081013107238862932) (lf 1810635) (lf 1810635)) (node (lf 113039213249465437307715638) (lf 7231952413996934955016) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1122437) (lf 17249067249) (lf 8781623057767711047736) (lf 1122437)) (node (lf 127005875314855) (lf 963877533244899358) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909063) (lf 109964048269376) (lf 15503909063) (lf 15503909063)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3227943) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 954875284275494988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663175) (lf 1080980469405351966) (lf 1663175) (lf 1663175)) (node (lf 7449960523) (lf 1130538757541249062) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187981) (lf 3490145) (lf 1187981) (lf 1187981)) (node (lf 93694038668630720082395158) (lf 7822176171160722800656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 7379517380278345973806) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177961) (lf 1130537661385048152) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269899) (lf 954870333050617872) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 828747552714588168) (lf 8389402717) (lf 8389402717)) (node (lf 17249001717) (lf 1153030365385375752) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 8781695121958818873412) (lf 2617434119)) (node (lf 57727112241161) (lf 1144021519011135528) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101460469257547055112) (lf 117661435084876) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941733) (lf 1130522263658627092) (lf 1941733) (lf 1941733))) (node (node (lf 112710479093893) (lf 3178809) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362444841) (lf 1144030866671910996) (lf 4362444841) (lf 4362444841)) (node (lf 1679505) (lf 9371729708147047514152) (lf 1679505) (lf 1679505)) (node (lf 139104127639757) (lf 1107986673805738040) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 7527055287578597376016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1080981569990737966) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 1071986464089030764) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 13087637548) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 116559507521576) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1107970729612066824) (lf 16980353181) (lf 16980353181)) (node (lf 17248887001) (lf 1153022669072302092) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 155655) (lf 14020088513050675347548) (lf 7969885233938512265236) (lf 155655)) (node (lf 352291) (lf 14362001475) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1062934733606715404) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152082650513412) (lf 3162383) (lf 9076870070726705397868) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 1144021519413788718) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 6198817663272125448220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1044920335768289302) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3342661) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 98965710602256) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9298122875837170237480) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 140750642249755) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650327059) (lf 3449251) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526441) (lf 1080973871395962896) (lf 12953526441) (lf 12953526441)) (node (lf 14564384981) (lf 1080980472223924296) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461525) (lf 6124958618387998687240) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597579) (lf 14093884496544365527102) (lf 8560262118987189125158) (lf 1597579)) (node (lf 125356406571140) (lf 878297595318222876) (lf 125356406571140) (lf 125356406571140)) (node (lf 8412634141899923931268) (lf 16107601972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843))) (node (node (lf 2885804043) (lf 3440925) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1135039057962696732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 891803996086911014) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973581) (lf 3408215) (lf 1140973581) (lf 1140973581)) (node (lf 16443154581) (lf 6641539514444890226704) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771093) (lf 7822320301741961707564) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040943791) (lf 1107994370387132486) (lf 16040943791) (lf 16040943791))) (node (node (lf 819742003734659206) (lf 107214463729699) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056347) (lf 112160655638556) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 138004279394331) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 1153022668803866632) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221601413) (lf 141304358904001) (lf 1153052358839484472) (lf 13221601413)) (node (lf 127005338427527) (lf 1144021518340046878) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 140747018035214) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3326251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 855780147877691534) (lf 131955086164003) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1958087) (lf 9298122870339612098590) (lf 1958087) (lf 1958087)) (node (lf 16040943819) (lf 1130511270958104632) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3195235) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 6420241635954756255760) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 9297978763947629002798) (lf 65427317907527) (lf 65427317907527)) (node (lf 1990771) (lf 140751985139800) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 131951059558416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 117658348077086) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 891797947497889800) (lf 6241820701) (lf 6241820701)) (node (lf 17249001705) (lf 8707908112678497615880) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 1153052359644790852) (lf 10134560903)) (node (lf 57728185999369) (lf 918828887084204067) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 139651667968076) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1130533258775068692) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908652483279650832) (lf 1135024762163740739) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1974497) (lf 1080963977401778216) (lf 1974497) (lf 1974497)) (node (lf 132507057823917) (lf 891820483057057819) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182836931262867980292) (lf 3211631) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 9297942718657935556624) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 9372080992216517935150) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798452) (lf 1108015258624950299) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12953313437) (lf 12080021539) (lf 12953313437) (lf 12953313437)) (node (lf 17114325151) (lf 138549740404776) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 698136016963354636) (lf 8523620447) (lf 8523620447)) (node (lf 1153056760913527000) (lf 9076861010750892507148) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 286731) (lf 141304224719085) (lf 7969876227838769135638) (lf 286731)) (node (lf 15369347241) (lf 15033983072) (lf 15369347241) (lf 15369347241)) (node (lf 97926681115943860034904130) (lf 117659421818926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 1098963530625744908) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 3326223) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 1008913530995081268) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 9371702679952213475356) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1071941933532561430) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3260743) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 112159850332176) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1144046258022760488) (lf 64327135158341) (lf 64327135158341)) (node (lf 1648386740300070958) (lf 972886377069330459) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10256632915856606773254) (lf 3391869) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516123) (lf 9298113855443775946768) (lf 516123) (lf 516123)) (node (lf 14564368585) (lf 7896161338824648720460) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 9445881521099734106302) (lf 9076861025044543668262) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 131954482839580) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504451858498) (lf 109963377180726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 1130512367651176462) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3359007) (lf 11476787339) (lf 11476787339)) (node (lf 4228243495) (lf 963880284506996808) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 7895963155152276619294) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 1044926383417786406) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 3277145) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 9297870661063897497616) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 9298077842039919706156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718383) (lf 140750776918086) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386419851398) (lf 878288798419763216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 16107405340) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 698136016694919176) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 8707745983091911983112) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 8781541999571487998020) (lf 1105927)) (node (lf 1035927981128999046) (lf 900827139132686376) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 747682760227078164) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3211569) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 1144026468625399884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624729743) (lf 7084324435803647606824) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478797) (lf 1130522266074546232) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 7527046280379342618640) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 10469531676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 139648580960286) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1044920334828765192) (lf 15101305045) (lf 15101305045)) (node (lf 16577798329) (lf 1153049057083326472) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1153040265150922822) (lf 11208351879)) (node (lf 101716168335497) (lf 131954482970668) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 138552693194836) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1130538756333289492) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 3350935) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1369129474180055056) (lf 131956429316192) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 16174915785) (lf 9371810772940340330536) (lf 16174915785) (lf 16174915785)) (node (lf 139104127590605) (lf 972885282054144068) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405154423445291048) (lf 9371756716550672252944) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076770979996205891734) (lf 1135039059573309492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549875) (lf 140754334613612) (lf 16980549875) (lf 16980549875))) (node (node (lf 15101075615) (lf 12214362166) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 100067101294636) (lf 12953575609) (lf 12953575609)) (node (lf 8523603999) (lf 1130485979237498892) (lf 8523603999) (lf 8523603999)) (node (lf 1153056760108089528) (lf 7969822180245194080270) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 1106053) (lf 1153060609606975708) (lf 7969822193439333613606) (lf 1106053)) (node (lf 12148121733) (lf 16912449603) (lf 12148121733) (lf 12148121733)) (node (lf 97926681115943859833552900) (lf 139649654702126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821465) (lf 140754333827084) (lf 17248821465) (lf 17248821465))) (node (node (lf 756683911430455428) (lf 3277077) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 954863182198366262) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 1080962877084827676) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760168) (lf 1130538756467507222) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11745222795) (lf 3244363) (lf 11745222795) (lf 11745222795)) (node (lf 12416622771) (lf 16107307024) (lf 12416622771) (lf 12416622771)) (node (lf 64327135043605) (lf 1080959579623637036) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 1044943975603830854) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279781031942) (lf 3506557) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564843) (lf 86871887822876) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 9371909871923351961676) (lf 778315) (lf 778315)) (node (lf 69826975162423) (lf 6789149491433807593480) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630618117) (lf 17249067261) (lf 1153029269094957112) (lf 4630618117)) (node (lf 100617059377319) (lf 878301993499017246) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3490079) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480269) (lf 6715398556030482104350) (lf 15906480269) (lf 15906480269)) (node (lf 15638012073) (lf 1071947981182058534) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731956873) (lf 3375457) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508519) (lf 6641584550441164013584) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 1144046258291195948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194349) (lf 1062968269717995608) (lf 16175194349) (lf 16175194349))) (node (node (lf 221195) (lf 878307490117713936) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 94568603549726) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 698140414741495816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805995245751) (lf 7969885227341442498568) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764803079) (lf 17248952513) (lf 8560262135479863541828) (lf 4764803079)) (node (lf 2751782921) (lf 131952669949987) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 16107765832) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1130511268542185492) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3277107) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485265) (lf 131955623100483) (lf 3154485265) (lf 3154485265)) (node (lf 1071978770662473870) (lf 6715398561528040243240) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3260777) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 9371720687753653223440) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1080973873409228846) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 13087522846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 100066832859176) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 1071941932593037320) (lf 16980353237) (lf 16980353237)) (node (lf 17248985273) (lf 1153055654153191432) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 1153052359779008582) (lf 13356032135)) (node (lf 15637881001) (lf 900815587818102830) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 138552827412566) (lf 15638012101) (lf 15638012101)) (node (lf 7986798663) (lf 1130494776001740822) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750407) (lf 3506497) (lf 25840603750407) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 139654083887171) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101141137) (lf 1080973873006575656) (lf 15101141137) (lf 15101141137)) (node (lf 9298240007368016167116) (lf 1062957274601717828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3309941) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974313) (lf 9297978747454954586128) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 9298122883533751631926) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075601) (lf 13087801408) (lf 15101075601) (lf 15101075601)) (node (lf 565315) (lf 116559775957036) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1130504670935449612) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 1153029266276384782) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 286725) (lf 2072701) (lf 1153012774004375572) (lf 286725)) (node (lf 123158188507280) (lf 14227767331) (lf 123158188507280) (lf 123158188507280)) (node (lf 1630403) (lf 139649520484396) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130522263121756172) (lf 1843297) (lf 1843297))) (node (node (lf 9740061023700435124228) (lf 3326217) (lf 1153052360986968152) (lf 9740061023700435124228)) (node (lf 3154468875) (lf 131953072652323) (lf 3154468875) (lf 3154468875)) (node (lf 15638143177) (lf 16913399932) (lf 15638143177) (lf 15638143177)) (node (lf 15638257863) (lf 1130512368188047382) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196806) (lf 3227973) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 92368640737296) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1080980470076440616) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 1130537660042870852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957683957892) (lf 3277175) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703145) (lf 9298023783451228373008) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549287205854937160) (lf 7896161332227578953792) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16443547861) (lf 140754334695542) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204359) (lf 69826975227967) (lf 1153029267886997542) (lf 1204359)) (node (lf 125356406571176) (lf 878288799225069596) (lf 125356406571176) (lf 125356406571176)) (node (lf 125908377182341) (lf 116560312827956) (lf 125908377182341) (lf 125908377182341)) (node (lf 827459) (lf 1130494775464869902) (lf 827459) (lf 827459))) (node (node (lf 900812294115631236) (lf 3326231) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739125901) (lf 131954280783936) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 9371864809538799108124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175145191) (lf 1130504672680280102) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622741) (lf 1080949682139791376) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 9371765739143089799212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194287) (lf 1130534361642156102) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532423) (lf 3441023) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 100066027552796) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1080987070233313366) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 7305739390291907379208) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 17249067233) (lf 1153040264211398712) (lf 13221568645)) (node (lf 127004935774343) (lf 131951999082526) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430036103) (lf 112163071557696) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 1098963530759962638) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3260711) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 963882476215304259) (lf 96218744414351) (lf 96218744414351)) (node (lf 1958091) (lf 9298113863140357341214) (lf 1958091) (lf 1958091)) (node (lf 16040960235) (lf 140748629696550) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 7895963147455695224848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 7896026214343152943150) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952557) (lf 1108004265991782488) (lf 17248952557) (lf 17248952557))) (node (node (lf 1286173) (lf 963849490866397200) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 109961766567966) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1130504670667014152) (lf 6510321693) (lf 6510321693)) (node (lf 16577896681) (lf 8560262102494514708488) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 1153049061109858372) (lf 4764917767)) (node (lf 3825541129) (lf 878297596391964716) (lf 3825541129) (lf 3825541129)) (node (lf 13490512069) (lf 123158993305676) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 1044920335634071572) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3211577) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020234769) (lf 1008923970718318659) (lf 3020234769) (lf 3020234769)) (node (lf 1843401) (lf 7379508369780556333096) (lf 1843401) (lf 1843401)) (node (lf 139104127639725) (lf 1130538758749208632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 7822203192758487072784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9298122879135705120814) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 1130534364192292972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14966579343) (lf 11677319203) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 117659019165736) (lf 17114325175) (lf 17114325175)) (node (lf 9298167940976408625308) (lf 1130538755527983112) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17248886969) (lf 8560181039900245147660) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 286727) (lf 14020088513050675216444) (lf 9076861015148939018260) (lf 286727)) (node (lf 417827) (lf 14362894422) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 109962840309806) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818524) (lf 1130533258238197772) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9740205152083120300038) (lf 3211535) (lf 9076897092324469669996) (lf 9740205152083120300038)) (node (lf 11611234443) (lf 900827139937992756) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 6715371533333206204444) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3162439) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 100065222246416) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 9371909852132142661672) (lf 16309182611) (lf 16309182611)) (node (lf 13503584176538450182190) (lf 140750642962500) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992488) (lf 7822338300747308433424) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101272279) (lf 1080981571735568456) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 7231763262812585050120) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 8781623047872106397734) (lf 1597587)) (node (lf 1368103) (lf 878301993364799516) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 138550545711156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843811) (lf 1130511268139532302) (lf 843811) (lf 843811))) (node (node (lf 5033287691) (lf 3473693) (lf 5033287691) (lf 5033287691)) (node (lf 3154468903) (lf 1144021520621748288) (lf 3154468903) (lf 3154468903)) (node (lf 12249124504285601103884) (lf 9372080982320913285148) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175145189) (lf 1130512369261789222) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973577) (lf 3424599) (lf 1140973577) (lf 1140973577)) (node (lf 1098979476296319124) (lf 7084261372214724771856) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330671253) (lf 1080973873275011116) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718439) (lf 1130538759688732742) (lf 17114718439) (lf 17114718439))) (node (node (lf 963857191810515078) (lf 16107724835) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004372394033306) (lf 116558702215196) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056415) (lf 138004547862555) (lf 2056415) (lf 2056415)) (node (lf 17114783959) (lf 7305793433487435923464) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1220741) (lf 141304358772929) (lf 1153055657374416952) (lf 1220741)) (node (lf 819750800968704134) (lf 878297596123529256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 16107700288) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 140747891392526) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3391789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176664260774) (lf 131955087138892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1630351) (lf 9371909846634584522782) (lf 1630351) (lf 1630351)) (node (lf 16040943787) (lf 891813891691561016) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 3228003) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 6715389541134645952528) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 9371765740242601426990) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 140751984877656) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312397) (lf 131954482741264) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1130512367248523272) (lf 8389369933) (lf 8389369933)) (node (lf 17249001689) (lf 8781695088973470040072) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8560262136579375169606) (lf 11208302727)) (node (lf 12416524455) (lf 918841537910636588) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 117661971955796) (lf 14564270279) (lf 14564270279)) (node (lf 7449944167) (lf 1071941933398343700) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474180087848) (lf 1144031961552699459) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1843345) (lf 9297978760649094119464) (lf 1843345) (lf 1843345)) (node (lf 139104396091597) (lf 891820488761327684) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981046450943836164) (lf 3244399) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 9371729694952907980816) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 7896026217641687826484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781667380) (lf 1108015261108060268) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15100797085) (lf 12080144436) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 139649252048936) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 698139315498287116) (lf 6510338079) (lf 6510338079)) (node (lf 1153056760913526968) (lf 7969741115451901263886) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 286739) (lf 139104664527069) (lf 1153029266813255702) (lf 286739)) (node (lf 12148088965) (lf 1966115) (lf 12148088965) (lf 12148088965)) (node (lf 97926090784102505085681668) (lf 123156980039726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843421) (lf 1130537656284774412) (lf 1843421) (lf 1843421))) (node (node (lf 92918464454789) (lf 3457297) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053937981860438154) (lf 1144021519816441908) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980235) (lf 7527046286976412385308) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1130534358420930582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3293511) (lf 11745239183) (lf 11745239183)) (node (lf 11363464596172608782356) (lf 116557896908816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327403610181) (lf 9372080988917983051816) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735787) (lf 972886381565771846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777044239291965458) (lf 3416479) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1007679) (lf 9371900831738748370960) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 9298113888429124780108) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260759) (lf 1152999579059339272) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409359877) (lf 9445881521099733975230) (lf 7305793459875714990136) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1144021518205829148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 112162400469046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 972862741193359374) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154436111) (lf 1008916280780783688) (lf 3154436111) (lf 3154436111)) (node (lf 14832738501) (lf 1080956280149180446) (lf 14832738501) (lf 14832738501)) (node (lf 16175145161) (lf 1130531060959739942) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956877) (lf 3359067) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508531) (lf 9371657637358869921808) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 9371900847131911159852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 140754334302278) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026205551422750854) (lf 878294295977984016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 138548935098396) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1130481580922486792) (lf 1728667) (lf 1728667)) (node (lf 16577650871) (lf 8781532959386884407304) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1006706695) (lf 141304224686273) (lf 9002902928456405270596) (lf 1006706695)) (node (lf 1035927981531652230) (lf 954870334661230632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 116561655005256) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3244337) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 963886874261880899) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 7379472340983537303592) (lf 16040681615) (lf 16040681615)) (node (lf 68726792478765) (lf 1044936279022436408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3178857) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7895981161854204739600) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 9371810776238875213870) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 13087506460) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 94569274638376) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 16577667257) (lf 9076861008551869251592) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 128105521160359) (lf 1144021519279570988) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 139652204838996) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 140747891441684) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1144037459110920259) (lf 1466419) (lf 1466419)) (node (lf 13758963857) (lf 7822320299542938452008) (lf 13758963857) (lf 13758963857)) (node (lf 139104127590573) (lf 1130522266879852612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271937331240) (lf 7084369458605781860368) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9076798002144061472918) (lf 1144046258828066868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662549) (lf 1099009161364930670) (lf 16443662549) (lf 16443662549))) (node (node (lf 12953297041) (lf 13087719478) (lf 12953297041) (lf 12953297041)) (node (lf 17248559295) (lf 105564659515436) (lf 17248559295) (lf 17248559295)) (node (lf 15101321431) (lf 747682759690207244) (lf 15101321431) (lf 15101321431)) (node (lf 1153055660596461752) (lf 1153022669206519822) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 1138821) (lf 1153060609606910172) (lf 8560118003799113007142) (lf 1138821)) (node (lf 15369412781) (lf 16913031292) (lf 15369412781) (lf 15369412781)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105569) (lf 1130484879860072462) (lf 2105569) (lf 2105569))) (node (node (lf 900799099506311300) (lf 3162391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 1135014320695902262) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9371765730346996776988) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 140747891458070) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 3293515) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 138548129792016) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 9371729710346070769708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 9298122900026426048596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 7969741112153366380552) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 141304359002353) (lf 7969885253729721565240) (lf 4630683653)) (node (lf 96218610196615) (lf 900827138461597726) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430052551) (lf 16107618358) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3522847) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810471) (lf 1144024269602144328) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 1080959578684112926) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1130534359494672422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187983) (lf 3408225) (lf 1187983) (lf 1187983)) (node (lf 65424767508503) (lf 6715371526736136437776) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9372080991117006307372) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 1130533263338471512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286299) (lf 900799095143424016) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130485978969063432) (lf 1810525) (lf 1810525)) (node (lf 140204310323415) (lf 8560181037701221892104) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 9482770506746634698944) (lf 9002983993249698086980) (lf 1543626759)) (node (lf 7046766631) (lf 131954482937896) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908965) (lf 891797948303196180) (lf 1908965) (lf 1908965))) (node (node (lf 112710479126669) (lf 3391797) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362461225) (lf 1135023662652096579) (lf 4362461225) (lf 4362461225)) (node (lf 1679561) (lf 7084333443002902364200) (lf 1679561) (lf 1679561)) (node (lf 13429720636300764741676) (lf 1071957876786708536) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 6641611572038928285712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1080976072432517166) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1108013062084804712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 11274838056) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 1130534357481406472) (lf 14832803997) (lf 14832803997)) (node (lf 16443580633) (lf 7969633027961332547596) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 1153055658313941062) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 900827139535339566) (lf 15637749897) (lf 15637749897)) (node (lf 13490495625) (lf 139652339056726) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 1130504671606538262) (lf 7986798631) (lf 7986798631))) (node (node (lf 81604190059559036492267526) (lf 3522881) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 139654084452478) (lf 12282405043) (lf 12282405043)) (node (lf 16174882961) (lf 9298059825442386935848) (lf 16174882961) (lf 16174882961)) (node (lf 9298240007368016167084) (lf 1130533261996294212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 3342709) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 7379562399781945344016) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 9371909859828724056118) (lf 53332287348809) (lf 53332287348809)) (node (lf 134706483601589) (lf 140754334629998) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105563720745104) (lf 13422362691) (lf 105563720745104) (lf 105563720745104)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 882790748511567884) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 8560181040999756775438) (lf 2072827) (lf 2072827)))))))
set_option maxRecDepth 524288 in
private def p38893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101424052038d0245aa900c8ab116d45d614a83ae920b45d448251ff80724772240c051090147f61058681047144d6344913489031204217517984160cec8bc808ea3f70adc11b51f9839e01248a651f787fe19f42a1843a92c3258446551b586760c5447291b4a3eb007401486670a5210ba8f9d161011947c6487898f10fa02328f7c01d004e47b62958180a3d7435c48851e9927623222adc6430e6d155e2ad85570b79479e8f086a0a3cb1a848f1c43923c3456c4ab51df857208da8eec3fd0cae145c20d5161910e23d448c8438886f0ffc21b4577880e11b48b045758aea16ac2bb51db8a0a15ca8ecc7530cce19228ebc5190835458e333852922c5252e202894aa3ab00e404651d38092073c8c651d1868646d24b0c8f512c21a728e7c54518b1473633e854f0875472e8d3805d2393257c04691c7927622128e2c06d01450d9e348807108990d961b2839b06cd04d60208135232146d610591b4a387011403880a2a38306cc0d88021022a027a8dfc8c51123261444851bd8abe11328ddc021003a06b28dcc01d035d46de8bb808ca36b19d40328238a367082c0a5833b047246c60cc88c7114725c445151af83761ff42f683d91056426c0ec51ad8bf610fc2b750d580fa43528d5c5ff0ae546a63008723106543861f590e0836b010404e802501dd06c60da8027036144c63d891308e0f054c0bf47038e0e18dc38148d192ee23428d3c6730d414696335822c8a4f149c2de51a3816203aa8d0cbc517820db45e1519f87c60d7a8cec153035d466e31a86370e6d466647a8960a32f054c0c2519582fa0cba8c9c0b1024d464605880eea31f1a4c12b49a787ba439a479c399120223ca1a4c349134e238e4c688e2a31b02c4076518b838a06fc07651898a0e1d7a4bcc99112f1461e8568736a30b0a3c018516b80ba45aa8c1c33d04714606340843987fe10e28bfc3ff00d210ea4bdc97112f545f617f83aea2f71a3c3245179847245de47f887ca2eb264443f517392b6235e4c288d6a2e31a7c8b7c23722db23fc4ab48d3931e234a8b5c3ff087245a60459167921e263c43e5165851a0b324ccc51f133224a64c68928a2c710142419161808e10ba4cac64910061d642de4873932a21cc8afc93f0c1920362e2880c88330ff420c515d87fe10d28adc98f121d456619e8ceaa2af01b404f480d8ff620328aacb19161e064c582475590061d542de51538ca2117435048e586ea23044c788e4a2a30a3405a8126a29f1e4440e514d82a6060207ac60507da20e2078c0f1003e03d28a5c8010bfa1f0441b477b8f1a1dec324514787821b74408481f928a251c47e459b90020f842fc884f106e1a2c2eb881f0d8e0622257c5f9228d12a6254859b095d45263ff85dd0f0620828a3c801109e45161f08838a287178440f514189322014300872910720e7436841898ffe207440f87530cc219220c1c18300420622053c0450cd20ca413d822a814b029c00e80a490cf014421548658a1a133c2b844b38036219c43240b3816612cc077513f90021e9c41b85ab0ebd44f6307882d2277268449e513987d620ea89bc65f04e61afa89ac35104ee0952899c66f0d454436203910ca2630f9c41a435b86b60d5c1d745d9840e17640ff510580220004882512f860e0eba896c78b0fe544ae20384710d0e1132894c2ff06c144960ef9125024d449e0288184a24b00ac0d7512390ba081a49ac98f12ad21ae43589350b0d07560df81d4a243054c0d9483b900220ea88fc97111d144662029118a23b10140298030a237190431a91198862137c21744bf8cc612fc21451178bb616f244dc991113525f64ab896b931e25aa437c86f12f9159626284cb0aca16f288ace451c8616f2889c66b00a610b2888c93b1215443e0ef81ad0056049a886c55f08de1132885c51918ad44260aa83aea20f054c027832d030902de0e280b6a20b194435090c3083524be4b88934916b24bc45a4325864a19a43ab8792a207084c01850fb899e43ea876d0ed1169440638482d290f722d443d90ff927a183a87ec6650e0143ee26682d2a1f31a4c12a50f782b206b287ac4b9055543ce0a981aca1e31cd4877c12505a543b64d1893ca1d705ec0ba8030a1d30494873c28d05a543962ed8534a1c7433c30750e19002180439a8838a1bf1a5412b50dd920e222e4c2888aa1b70e345f7489d92e222724b3c98512cd43663ff881ea1af264448250d58d2a0952869c93d1257268c49550d1915624fa467c997119d433e850893e925f268c4c9487590ea24ba866cbd518a607b45dc50cb8bc2130a864c587120a264449950c791c2263445650c5871a1af43fa4835900220d2861c90513222562860c6c70dfd42fe14682ce90ef21dc4ce50bd81721b4c85dc28d055534be5c682e91a5d42e63ff86fb1041429e3fd90a6a16f42a41f950b591f222ae4cb88aa91bf265c46f50b38812102c2de50b182c21d8429b50af85fe42b614683aea15706e42e981c8a153428447c50a78ba6203a4a5c667085d23fe4c788c090f321e447f486390c6252c31950a582a600c2851c5050a6d42864cb8994a13f23dc84ec9a31169426e4d488bd928e22f24d0c9a31341426605c82aaa12f26844d188f690ef21dc45850958372171c1da81c88c2706ec2f783cb03b1184630985990c21424e36883a90b79) (ReplayFast.packedGroup 6 0x115c950495380ae4a524a8c33d249d253e02d9274928f016c8fd4945880a476249dc069244d24e61ff91cc926f01a492a49258ff6451a2cdc7ff229d12be2cd84ae839306e40e441db8376076a409c7fb1025072e0dc81ca839b06e40e6441587fa105220bc3fd082d10761fe841c83bb06ec0ee41d98376076211dc20b047508ce105823288770ffc21d4237841608da11ac20b046920be3fe882e90571ff441548298ffa20a2407c7fb101d10f61ff843c90231fec408482d8ffa20b2480c45d257922fe48088be9167240445948f5928e2512145c8f5051521c647a8870912b23d444a488791ea221a46dc93b11b521b649d886c922f24ec48b48a592762292449c93b112524864bb8924923725dc48d489792ee225a0a8c98d02a123864c688e091bb265c46e4899932e226248fc9971241167e4d1859e90d325c4434491d92e2261a248c98509210bf64c882fc911326444444861931e2182319c9550c6523c64a9863291df254431948ed929e18ca2cfc9370b3d237649c859e8923247424848db923e12421ccc8f1073123364778398913323b41cc42fd91b60bf2434c8dd05f90a2e466828a82a322640a8401b90d2006a430c861003521b6436801a90e321c400d52c38c861bfa90ec063243947f603491fca42b116490a5189900646228d4c801235146060349180a2871ffc8a14867880a219a8a2c801228912fe20284bea21b01ec88651378d1244da0afc1c302bd1d7e401875e906720044194837900220da41cc801107110ae202842a8863101421846d1900a1b4240ec7ff1039206e3ff881a90331ffc40c444d880e1132288c40b0a2107a60e081e890431ffc41050a78786429a216c405085910a62028428a1f301e487c45698c0215a293fc69124fd44d603c9134a2970f9c8a540f5900203d286fc07d21bd444e2029112a173178485c52c1897610b295bc3a3073a0d8221ac67307fe479c21a521188ba484211cc67504164adc11c51d788ba475a95fc0ab02054af601f91d6a2e3073c0bf802b01d524d612f917086cf11dc203855d06cd230633988c1126a469a912c663244942be1f190ae916322c41cc894711e14aee0a992baa47301bc13a9208919723d4465520584d21a7a487c2632471230610583ff1182243c11c920508754aee1ae81b2a2df097c1059133057245ba453c74f0a9e0d0c453517184160ae48b851398bfa44e2908c03f22a6430c8eb51b584c646d2453c1990f46484445352b984c6460c95bd16d0d4143e61ae90f8a56b16cc2bc52b38bf615ca958c353255f1a4c12852ad927e249e4cb8926a3af0ff432891d6a5370ffc94d452f8eaa16f40ad85108a4f14bc293441b87fa106a955c20b047148e6105867524714aa6095808aa54f01e41ae918ea54b19cc21c52a38006022a950c64f234d4a7e01b808ca53b0474018529b8a8a10ea8efc20b23bd4a661a990d4a52f0d4486a52958cea47ea949c6510cde1a7a948c13101154a3e33991e2a4131a4c904528d8d9216f2945c2a7075d466644391990d3d4a268cc88868ad31cd489c45638ad2158a442c087053e2214178893b11b14a1e465863311ea255223ac07b08e94a16460898f250721f4043528189b216f293fc40700f615b4226527d825e021a4a6c7110c6625b44c8894ca36701948d9527b8bb614da93cc013020510be028842f085a14bc939524f84c2016c33f924ea27b17b489e40178cee005a4b7c2b70d02082c1ff927712de25d44c288f51226231444a843d0476064c08352778d861c4293ac31524dd25964c88964a4e7124c2de52718cae14743b8526f84c20cf44729182a4db040c446c98f111949ae4c2896ea4d30a7c32a84a3246146c602e814b2361499e46982f0a3630d0c2a791b123f948ee105923aa4cb010c05152638e22498646588f512e9120632e848092ff232c3b888f512fd497e0ef81aea4bb04ec04f498b808e027a240c52b090123ae4d188eb073123a692e88e8802f1b0c3d189831316264447a894d114e18cc00b8198a4bb25c4441525b841604bc15b808f22ee08ca92cc519007e05c28dbd1b723f7082c12e91faa48f15149235257910e23d448c8436a48f0ffc1308681248e495619d91fca4a7010c04f5251a37e040a927d1830e9e1e8c90888caa49b1edc1b2453d8086027229cc5390b4614f2919c0692465492e3db8574a49310142175247a3d210ea922c4392487040c4488912a48316cc2d6856ea47f128c91ec29f17f505060208141013948ee11b82f511a7234c460489f931e227a91cc33b047148de2d9856ea44b101402692249217189c31286210a9e473419f891712161e8a91ac38703fd0c7e18f83aea46747dc8f491838416460a918c6c30dbd48be1958182a45b073c07651bd8296066223ac687080e11d48de522b8a1216f2914c6410061489e1ff8343239a47f48f4d1e9122d4896260842c8ac7158c2de522383be06c2910c5fb0b7947c68f89180a43f19e4388521d8cf210e290dc1cf009203b290cc05d0871485e3d38648a42b01748fb52138eae0eba908c8f51315483e4c8894d0c651e9633e83ff239a153c48b87a5121724ec4c4486f90de242a4c0c98f130148364828088a417082c02d91838cfe460a048c6c70e01023e0478001012148261a98254a40f0ff401c841aa40b14fc19881b28903)) (q (ReplayFast.packedGroup 6 0x4d9e24a86d0a6cb0bfc1b15363a5d621f2915c4d91fae48ac22a804d20d14d86162935b811645dc11b499193224d6c845936326c2012c7f6536389b23f5c133904900a641a43f5845f21054d869ad908b0066007412c84d91fae09741338131206a41243449135009e095480d900f066201640a5808910fa227c0cc853f225641ec2a287eb21054d7e48b8438a6af49b443e499189b23f5c4c8935704b213647eb865f045608a49af826720914d7e12c84d91fae42ec12e90350d120dfc128535d88d610b29adc4d904d63f5a9acc69504a54d5e135908aa2ab00d40959154a6ab4d4c21c522b89b23f5c22784552455455602b9354932313647eb91552092264412e9034a2ab13641338fd69323096426c8fd71ee63dbc135908b0cbe4d0489a8689045608a403e8075063a0a8c80283af025e0d3c12883e920f6406c26c8fd70fd6420c2ba899109d645529aad21d26a7459c044534b80de05024c5c4892691136626c848913164d260a380a49317262c13d904897bb0cec5ee532780c24d4a4c5c98b2696422a8f2c53f087945be032833b2555262e9a4903504b6136433a898b20f611dc993869d12ae23fc96091e5200a019426d901b211a157c15c8235066245ba993c4d90ca2193c8349163211d479633a92c1046e401415c932693174d2481a867504b6136403491e520d2458c241908f0c9e051c4b0898aa6a702ac09691bea3cb4d2481a80690cea096c328845323c94d46229806726154d3e0a3809ea69b19a4115534b89b21f948485253828e494a9a4c06f008a09c4051848909b14d1e17f83e306c54d1617891730d494d0e2d08572a67701bc05152278cbe08a28b6c25f25ba45b48a944d9828e1362910c5052441479e28c841a89b3479c83d84d921064cec845804525f2489c1389034a44f011422b922700da01a49a1900f02a6027c460847f0ca241a29a1c0450ce6489c036921120d211fc04f533b808a136413f92f8a44f09648f5c04525f1479e02284d908e6455a26cc4d920f611cc26c907b00e2479c4878fec89b3406c26c900523ce3fb4020908323d6489c81a806f266b09c405052278a8a017c02082b70d02489c84593351232232c96e825901494cd62a2843b08a248ae834865d12ed489e340845704be489c21d51eba0361514802805f089e122c84586730876246446591eb206a097c96e51eb889e406c2a2900500be122c84586730876245c4af891121ae01bc23f90691202403c29e825922a513668f38fed008201ac04e91e71fda406c26c9082921f010404f44d984b202c40358f731ede09ec138827f209240d484580650cea243c19d88c711fe228c4ab915320d219ac88e81490332151483d846d0aee135426c91130bb648aa8f3d33b200a479c035933ea3cf420c80d933b200a01ac8f3844f08e64cd4245853d20f641a4845900f00ce151401e867323d6475a8f3c44f2036420c12c8473091611fc83d908b20d2019c2a286730ca2479c21d53418d12197c12a8253045642bc114533ba67604b480d908308e641ec2ba92eea67b19ac115533b825a03dc05c908326764cf42ba8071267f011404f533d814a406c58c91550a8a41ec03891c1070a0d9299dd307073a0fa41ef82ab16164ce6588933785b62c2299ac04708fe0282999c66b04514cc694d854510d721ac48a498b9316243c036901aa65f17ec2b7532d808a0272995c047090a0282994c4cf20f54c9e26d908ca64b19d41328236a6471a0403482b924e9105e01f841685970b2c3478256a3b30b2c8ec532187ca0d8a94dc06725354c7e3ba8648a63b02ac33e9244a6370f6c1fd53198c1a237449f46238c464c3a921c063243a0aec92153178d26094a98ac7a3123a2572083c2950c91041686186a48017041c0058104a627057c018531192b21a6a987c2bb0e214c362988430a61719cc984c65123c94c1e30181e8a60b430c34d530384b624da86ec655015600f414f80cb21ba1062980c67504be46fa97fc60704054bf62998184882f146420b52fb8c0e080297cc06d01394bde0e38208a5eb019448752f3865614ca978c57d17cd4bbe2a28b18a5db0cfc2a38c3aa5d7456c8c052e982ee057a973c64f0d414b9632b841aa5c714ac92452e18ca224d296fc60307ca07a296ec2b7046d473e34082b7239d4b6e023865d085946fe15b91bea5b3494411952d796f2064c5c552d58602057a969c27900de02828f5d1eb08751a9635286210d454b464ab869a929714c44a552cf80e245e2966c60503d14b2e24b80b6a593196439c86bea58f1f7c29d52c5a57a194401f895921ae106a960c061056e19d411b52bd8ca21a7a95dc68d08994ae68c091e923f94a863fb87530fe94a56031924ea4eb489c8c0526f8c9e1a9292dc6630859495635987d30fbe1d7c324524fa3021a0415b9226a48f0cc43e151bf820646fc11b5227923247ee4658236a3b31a3c12951cfa4a208ea00dc89d003547363619262a3831a5422651798d0e1132297d0b30a5d10be202842e92df01844b7517184ba496a8b7c0732381453e22d91caa28f09848bc5125809245c249ac6751269443e3269204a12719d48b749a38cea4ae24cbc05b24dd1e9603387a4932311648e7490b80ce242a4c7c069248d2636039910e930f01cc8924985900a424a4bbc405258125c603c92ba92ab) (q (ReplayFast.packedGroup 6 0xadc119494b919a13647eb900500ae032483480390586022c43e888d10fe435c80789911296075c7b886210836144c8fc8fed015604027b8c8cd09b23f5c8028057019241a401c82c3011621f447f871525ba40d27b6c67522a5264682488cd09b23f5c80280570e2a40d480d833b22e1252e8078153119a13647eb900500ae032483480390586022c43e915b0e2a40d40d681b100f614fc83d868108750b0e1619004919b0324834800b09b23f5c22a89908e2702ac119854181fe063425942c389b204bc7eb40c98e2a40d48078051057a0324841852b200a19ac971924920f6113c94a42bda01e1c5481a84d91fae098413290490e26422a064c0c91fda0af48ef908a857b13647eb900508c604bc9b98715206a13647eb900510fa23fc15e895321150af606491df1fd9032680780510e2a40d480284d91fae032484582650cea0af44a5908f0c9e0b0c841846305f7466435142c3a01e014415e852b0cd6492215ec44f0e2a40d426c8fd7200a0324845867504ca0546351887d11fe251a064d00509b23f5c0958035201e1c5481a80570902420c9b8907b0d0211640649353261103268078481210613647eb937120f6116438a90350d020ffc32e800b0d06401409580ab006a01440b0820b00ae3db47b8842d093e1d0435f82590d4621fc43e8889096623fc8ad80cb019208dc8fe929b08760efc15e82c305f615040a888cca4f300dc22f91e6a123012c114500fa01e13647eb909120921c5481a8261006e401402b800b025e021c43e88ff25ba1a044c85091a01e424493c908aa65319ac99452798e2a40d426c8fd704ca00dc8028057025e4a149605091a00a1c5481a82b709b23f5c097825d04fa197c01b8057010e21fc43e88ff111a4b7431687eb210649e444d84d91fae00dc38a90350416401402b84b301563fb4025822b061a0ca40b8851b211d1c5626c8fd7200a015c097909126ea422c9c390490e2a44d43f0901b211e4e2c8079137089e1fac044908310fe220c28d90d7125e161c8ee854526fd4e2e9ba908b270e41249c4c04f0e254e1e26c8fd704ce4dd4845909104e62faa9c2c01d04554e0e139822aa7030ebc3abc75706154c2626c8fd700ae11ac2279308a6ff41a4235907aa6f7094c8578254a6eb4dec9ba84d91fae09ac802812f160e13ac5f0537d80f20d4412a537b89b23f5c22d937120f54de60278669065a08aa9bac00b26ea2642971c46925c54dde097916aa25704bc895537589b23f5c22d8673200a015c097916104b24dce26c808f1fad4dc6266800aa6df19ac0298430a123002c3a19090a55300d48b5508d852e0eba4c8c4cd20f51a8e01a80572551188e0a983270309149602d80488017188c8e3895f0a4a4234005908b0cde2644351529784de4a5a311c5250c463fb44c884d91fae4db6098808ea653014c9245309887241ea7b9d1990115233e86184188a4b13647eb844f0016422c22d907b08c6420c23090691ee63dbc335911300a612c425b92490a4a132c2de45598ab215542de46238016422c26c8fd70c46113c23090690976444a311d309132213647eb88cf200a015c04688cf200a4234005908b0cde264443e91c712d6257c311869e919f233c9945341858a4c92984c8cf20f613647eb803920d219ac916c46724d948ae193817e919f4234005908b0cde264426c8fd700ba233c094843922d6245c019895f2455233e26c8fd700ba4234005908b0cde2644467804d261241a2467c4d91fae01748468991119e401490e8919122e221c4af808d2457002c845899109b23f5c01c803720d2403c33584bb24da10c423d85312106255484748cf816213647eb88cf007200dc834900f097648b2467c00b211613647eb805d211a19bc4c891f2801713647eb88cf02623fb402584d91fae233c0988fed23be41a401c800b099e41ec915805d13224d04046536b8c36165a9a0c4d91fae002c267907b00ba26448468f731ede21f447f8049206a01d426a51df8cba11f493648cf8016264484684d91fae3dcc7b788cf20f601748ef922b08aa41a49b5887d11fe01249a09034a6d713647eb8fed006a021a8efd08d119e41ec4c891df264640d28efd1df20d2002c7b98f6f268301d402984d4a50301444a5526d809a25da8efd08d119e41ec33c84d91fae2644895c03922d5233e267800a89ab09cc9a043f18cba4d721a7c4d52501012633d91de8017423426c8fd7200a015c15d812f0016412446788ff22b6223417a90350d1209dc08180a901563fb41f8907b00fa4354129834f05a60a3489581cf00920514075512ba00a002c82484d91fae423446788ff05ea40d413b915b111a015c09782bb020602ac7f683f120f64354198807d226a406c44f900f0296066429f912a919f002c824871509b23f5c097805713224a0a38ac4d91fae00cc01b900f0e2709f432f8629864e08aa005c4d91fae04bc4c8908d26da3fb40058033000600e4834865f0c5221f4047844f12ed18a626c8fd7025e0aec02b926c87e348ac90e42f58cf6251a005d08d13220aec26c8fd7025e4db402b936b10fa25ac44088d7111a002c08180ad05e20bd431483b307e217d441589a5119e0a82314c7130c521c529b6c4d91fae04bc84682bb00ae264401a80ab26ae4dae26c80871fad4d8633d803502564d829b4c4550871) (ReplayFast.packedGroup 6 0x37dc129866d0d12382413593fc9457097451548d3853e234c2518d1b1a66336417084f116a9234e14f8dc90262234c75482530d2a1a247778ef908b609ac66b8cdb09fe2ce2469c2b904ba334a20ec04f008a07140e1911d0066096410b8a2d053e10746e4813123963aa415c867b00b60bc44698236a39709640e281c3223a09bc1398ecb1df219bc537910f15034a249b64a6f873e0e94227845b08c63bbc77a90df23821a548868a678aba0d8a20ec29f037e128c32a92691a36325c69089690572444420c841d02d639546dc827308c2399a516c2590d8601140e281c3223a37fc6d88655145637dc1398e090cde4ff2515c2b90cf6016c93182368d770ea415585bb03860e7c2d481c5249e4474a0080310986101c5158a2d053e472c7088dff1c0237dca0282cf05723824545827f0d7636c422a8a7e945b101c2d485bb09860ea40df839f1c1a3d9477e8f2114ce0b3c75c82b9150203145164a678cf200f412c827104e637647a9813108aa01740459289257928ae1d482ab038a070c01885a90b764474261924f037e0e7c5378a2b281a38347b280bf13725044533813f05a5504615d813f1c7d50361d482ab0b5216ec0e281c3223a130c018924f073e472c167940d0b76070c2d881c50062503e20384dca81b070c0e281c1024e00c42788a74a80f501c15d82b71d79501e2dd85b10b5216dc71282b922294d7e0e281c109ca049a927c3a9055616ec0e1839f0b520714a03935f09a60b34a06911d280200c42618407281e37dc6f68dff1c020184927845308aa382413f8db0a81f0a7c5338a6f09463aa415b8e2ca81b0964a00c1c3038a5002a05c3cb07e529be0e181c514de00c29afc1c3038a00c41d482ab280e383475c84071e421a042028efd007a18ec114822d04b24d7c7a9827f1bb204c422a916aa6bf096475c84071e4201a434084051dfa114ca05935f00d21a040e281c111924b0411b8e3f055a04f4093540b880a3bf42038f2108a61a6412c8eb900d200f46ec828102620c9c194808b1cd63da443f90d709b1501e0e181c500621014203863b280e383477e8f21007a08a412c827104e637647a9813108c25026339916aa80f16a42dd84050986472e31d8407080a06fc8e5829f14de28ac25180bf1dde26e4114827104e6372477c845b14d613fc53a51cb9bfe380432a822904b209c41398db11c1200e423091caa80b3844706864d038607146fb911d006237fc2038e01280701a4229893494cf070c0e28a6700614ffe0e181c527fe09641358db1008a5006018863b04514ffe0e281c3223a37fc33793fd0062101c31d8e010452114c13892191b614ff60e281c3223a37fc01980451b62118434f895f238e4fee0468f7100ba37b49fcc4cf1c01166e2ee859a90d7150c43591f6a7ef0ca411353f5818a072a9f9cb670b022d8a9f8c6630cc214ca9f7c5c5216e20429f6c85121b14fae2ff87b7035215ca9f4c8510bca207486c877527c10d161e3834507e623ee47188fa8d9b201436685bca7cf06840d38030a7cb17b43fe81b90b8e23729e4c32d27914f8e14982d2a7c31bac37086488f1f1df43c786489b1317ac2f68d88a7bf171c05e53dd8b8e02f49edd0d10c194f662e380bd27af434430752818cce4a0492480e581ca07522d6c5b30b5a15ca9eac1db27a743b430653d1934242741ec93b303b61c2407b84dca56b17ec95a84dca35f1e540c591ae817b0efc05e81caa79f124c26140918e7a02429e6c78310394f2e2f290d8a79319a411653c78e6a0b4216ac7af0bfa20da168c2d5073a0b429e2c1170e4e0b4a9e1c8450f5e46a29e0c7af0ad124962e188731249212e42593bf8e4a4ee29dec23d27774adc16753b987d620e29d6c5d7275907762fa83d90f3e07729dbc075049d4ed693f91c106c14ece1ec85f510594ec624d80b6a75f1994114530982c24c229d6c85921b1156e31f855a83bb064c417909b03b9440607b9100a757199411353a98b9e24929d3c8450e4a44c29d2c1610a414e8e42993a18f0a2072087c49b021e02da9cfc249233d4e7643688f0a7371bb43718648a7330f344155397877a1da4407539381b64e4a9cac28d022e1cd41f582d2a7270344018539185fe0cba9c7c79503160d929c6c8530bae20729c5c68f04a14e1e39283eb059e01d4169537f934220b29bac3050a12057a9b9c66504554dc61e185d30da620429a9c5050ae14c263b0832ea5cb01d401852cf8de2436293ec6f323b3038415551d78da60aaa864c0c5219146663cf882aa2e30be447550c9881e073486484a8894f432425341cd87721724062816b0399459e08982d2a193248445750a58cd2089a847c99b124212aa845c5332107014492d507b809e0892834c18b0f2a0d8a824c23d059940d632f82269177225c45d501b80b61164340808d22ce10ea807c519007e432420d50058cbe3fb602282289faf11e49674f7180ae49f24c8c0732149252e3408236859701d416548cd8e821afa38ac037253e24148eb44d98a3a4b92064c12922d5002e00584d301910b0e335847b24d90af603a91d88193403c064804f0579032646684d91fae401402b80c920d200e4161808b10fa23fc38a903525ba252c8078715206a19d49c4908a9297233426c8fd7200a015c064906900720b0c045887d11fe1c5481a894b0662)))) (q (q (ReplayFast.packedGroup 6 0x1a8c1a982cb1c654d5e26684cf1c221a8c721522f9dbe13347674e2984d600e4328890108364774289922f1bf604c4351808b1c5201742678ecea45f4db40df8def245e38520c0c1c3037e013c0c05345a4f219446d88dc5007a4d1412c825f1b824d5c48091dd1b724de46f05357a41237943389304a68b4d1433886751bca37041379208a68b00f432881c3037e1a8490889591b72435c20d91dd0a263784195804f030d49e632881c3037e09a493c86a1242225644af90d7238e4d146d88db9007a106c8ee85131bc2013c979c32d030d49e6134866f0ce64d5c43f92f3268a49e29abc67304d2070c0e290d712021a944af91c7268a37346dc804f080e00c29a2c03926da4fea979cddd26da384293cc4cd1b99498e363917aa49f080491fc61f07f548f62028407091948a60e181bf0b5216dc0c092f302fd487e3318f72a39719c43505111838607042af81aea1bb198c23d8f73897210b2765c4e704093b06130808c9ce30cf454c4cd98fbe336269ac1c3038a48a2699c4e7040134c626f86be9a5b1ce436392550d7d348e2d4874509721f7c3818cd98fca207235dc1c3038206ba20bc7830a6d0bee35d82fb082e01146ec447588a2234c79e441785f60ea415586bb00a63bf470680330262013c20b8f5308ea33642308d1b84d6502223ac2fb07520aac35d80531dfa00cc706804f082e3d4c230826b1cd604c471f80570d461c5443e91c71e7a23fc4af92c11d724a4c7b28475099a45ac79044758ce219cc7b78f210aba11bc8e044179dfa04c423a841708aa117c7908f3d0d0e1334267910d1eca38fc74880ab0576015c9ab8d2088eb197c12c825d04ce089c75c8edb0d120dfc12a44179dfa197c735847510fe21f444190d722b6447c26c8f69082e3c848c08eb904e61a2411393f704aa0c3476d8ca186620dd220bc7df1cd63bf40df85a90b6e3cf429a84170a3211c469680c5194111d60988d1b1a42022c79e8e9100ba11d47904d2180b2021a68dd36d1ee2116471f8cd9899e3c82515c0ab025a032a17dc6bb05f634cc2dd85a91456103425184c30d760bec1d482ab247a34ca469c1bf0382051c20ec61b04010bee20e82fb11a6133470048d385f6107435d803309a637b40978cdb1c121a0c4698cd908b238143f28e1a99b300cc0978cdb1c120174045887f21ae00cc0e181c5223a013c6ff8def0caa49e426c8e050fbe3852469ce0907520aac12c825d04ce37dc6fd82550cbe0dfc11342fb883a1aec019813111a6336417d8cdb09a638ea66dc05d0c9a09ac22d86731ee50bee17d8cdb00a63be266dc13108aa258a17dc64d04d6116c33982fa99b300cc2668f1d04d6336443f84d31ee238ca66cc64d0386071486b911d1dde128c2308418992f1f9c7694a6d89a638b24c2c7e51e65234e20e8131053e1aec01983a9055616ec0e185a9038a234c4c28259223a013c10b827d098629b45fd84a31d963aa402d808710fa23fc8c187c71e1129b62d485bb098606fc2db88210a7629b46908c971a6a34c45aac76902d639c2536c4a31d963c1472d8741062a348a516c419120a022a4c2c8d3053e107435d83a9055616ec0e185a90b6e071488e804f0cbe40d42618985145a4fdc29d8a6d04ba3aa472a8ec1094614746984a6d8e82336a516c29f1d4a3b2c12e8a2c930b0a7c1d2836b04ce2612469c29f0d760ea415585bb038616a41d281c511a60dac1338273223a013c81a84c3130b0cbc66c87d909463c3a469c273083a1a0c09886bb07520aac0e181c5057a094c12a911d206a234c38d913706fe113c7148ecb12c7128c86e48d380460e94027865f206a45ec4428779065d22161d285b72412472a20ec6bb00460ea415585bb0b620e7c2d483a50b6e261420e82cf110a0964469826b04ce2d544b18f5714da3b7a5aac3a50b6e38246fd8a6d8cbe1a24904921e92c716a42dd86bb0b6216dc4c283a9073e1074167888504b2234c135826700a6130c169803300460aac098896314da128c68d4a6d853e045c5aa496392c63be432a9269094611544b4c969222210624b1c67907fe0a7c3618689247e3b2c32f865524d2128c324896314da1d34431523f8d120e942db92090cbe487e32491cba7ee1d7a469c6bb11a6103451548d3a39636c41d482ab0d76107446986c3055a3724934896312d6487c91f51cb808a1aea469c5bb0b5238446ee829f008e234a442c41d0d7622148e58a2aa47f0ea41cf90fb1b99472e1d482ad073e472c36180451b6249a44b190fb12d6487c6e651cb808a3772699c0451b6128ae02980451b9122161d4839f083a0b3c16982ad0d760aac2dd81c30b52071488e84c3110a04c4708923f21f61b0c700867900ba1c4421c8973922e25ca442c04f038a070c88e82ad006628ac69991cb110a48fe6ff845527f1472e0e281c3223a022c43f887d1102435c8ad88d705e20a7c6ff8def0caa49e426c8e051c2a4ffc3ef8e089a670ab47088f01053e128c66c82731eae11849a24a2b838a070c88e805d27f228ac14f82f111aa25949348d1b899e3bba66bc5ef27a9334e944808a967304fc0934a2d89463362515c4cf1e49234e2618f0109462fea20ec3a9055616ec0e185a9038a4474261841d1e0248fc708441d8b5216ec0e281c3223a130c35d804507520aac361841d11a637fc6d886551456) (q (ReplayFast.packedGroup 6 0x3ad4733825d2362022c746887d0d76456c29f922e945b133478e805d026200d45168f5f0cfa2d5412c825d1d6a0af41298e3b055a02ac9224b558cfa01740e181c1011621f48ad8939245e4d5c7464a2d899a3c7402e8131006a1cf43638a2c9647096412e82671d6a482476b4a57806a0174045887d111a456c43f84d31c7645ac21b9181015604043178eb509664a9c0c78e8c945b16a43e787c90fae3d6c40e8ed70cae1bf4133849f1459061e4c280c702ca061c59187d314ad2c8e26682fb0e7a1b1c2d8839f164620dc3f28e051e2e3d1c01a81310cfa45ac1338c9696471a0c39b8a8f09a60ab489b93ff090e381478b8f471c6e017498e41878d06261406382fb0d8e1cf433281650b620e7c2d4857b14ae061c41b8a8f226e137c37e881d0eea1e1432480232705061e26685b70af616c42b78683038a070c88e82fb0cca1cf436385a9074a1f64299875f0c92061c54784d3226e4ffc27584e7139627242be89c4830f008c3ec868305f6199439e86c7107a1bf40c382111a612a3e1d4839f0e6e29be26982cc94af1a0c06382fb0d8e1cf43328165038a070c88e81bf073e16a42db81c10f9a1f543e383fb0a66207437e8a570062061c10886bf09e613dc1024187838606fc11581870d7a2acc55e8a8f16aa28c252bc683042634c24c2c0c705f61b1c3328165038a070c88e8db11b92375434184cd1b9a26146e88a570062192402782131b7214645378dc100d22a1c6e88dcd10d63792537cdd11b9a095415e87ab1b6a3794031886a94af26142668683038a070c88e86650046295c6e0827304aa4e0c1bf8a6f150f1f346f44a6f838616c41cf83a50b6e07042b781af06c5295e4c28dd11b9a1cf42d885b714de295c6f2856f0a862baa52bcdd11b9216a42db87d50f8e37142998de104b6145c52b4a6f8d0226146e8825904fa37149198de51e0a37a24c2c6830cca1cf4363839f074a16dc24387d30fd61afc89b8de51b8a0d8492a8e711b8105960e281c3223a13340b28dcd1b9237542288dd10fca37a20b2c16508aa117c78e89851e2d05967778ef908b23bd43f28f0e818f070c0e280c702ca44744d6c4cd0596118422d8f08859737342298dc882cb031c1d481c3073e071488e81651b6237746e484531b9a133c6da82d3025a0aec165825904be4d646e042cb838a070c2038031037e0b2c6718b6b1936084c68e80c509ca357a165c1c50386101c01881bf09e2138c59d8b2316ca084c0628b4c82cb07140e1911d07520e7c135846108b637fc7808eef026219bc2038031099e0b4c71681650156015c15d84f1237e2cec754826f14dd05960278e5b026200d478083a9037e0e7c1698e2d0156015c15d8a8919c6326c54382171a86058c259887f010d031e165934504d6346c01a8131018e26b4a048164935b031c9a282cb1a3607140e1911d19a6101c018804f026209ac1d4839f099e43ec4d6887d238e23fc44f895f1cbe11bc9448e4300ae254c75e86952382443429f9110a5134a4c6ae82bb1c5944467218e6f1d2a254c0a58ebd03320cc412b4e5f9e824a4c77a49ad806a1a8c0458e3700b244447104165838a070c88e826b1e4a3bbc5409292818f4d141658d1b026200d40e281c3223a0bec3328cd304d606fc36392891e120ff432884d3099a38cc05580570d4621fc43e90d7111223fc446841b0832254c0818513093e3ab415687010d1e094c14c82130422031c01881871cbe05940b589ad09654a269a282cb1a3604c4a094d1b838a070c88e8e051bfe4a2468d8e10a51307140e1911d1bfe00e4328826b0cde4a4c94489571c02456c90c4d1b8072133470094051a3549e63319278a80b134c9ff528984d6133470894050cde04a434f9289011601648888df299a74d1416582fb0e7a5034a088cd327fa4ffaa09c0351a35334e17d873d04d6070c0e2911d282637fc7088e0100724a4c02e8cd2a82707140e1911d04d650547808f250ce6504aa0ac1c503864474135866f28263bbc92193fd1c59504e01a92bd12be471c351808b00ba4ff4719541184d6070c0e28e051e823c5c01a81310cde0174045911d238e3bd44af92bca81b0bec39e934504d60b2c0e181c5281a38147a0866f223a3bd495e895f238e1a8c2678e36a81b0bec39e84f1280b133c23783a9073e0e9416993ff16862d8ca03869504ae4704886855d04de0d8a9ffc12f026237b29a2c2cb07520e7c6d88dd1268a37749ff940527fa11bc6da82d3025a0aec2788b62a80b4ffc9a282cb1ba211bc2678ddd07520e7c6da82d3057635729ffd3451bba0b2c6e88db11b9a490c6da93fd837e07049fdc13f08394fe60348934a48702ac0969242a68b36c49a2825904be09a46e08dc50d1e094c15e920926fa0ab46da8de51b7a02ac096867100be13349228dcca68b4d146e484cd14da37329abc53f035d3c1639d86c70d1620c426987371b6a0ab4055812d00c64912536c4d32616018c6da42cb838607141658a6d223a3722536c26b268a37fc9ab91331e023c3c536887d22b63c14784c4cd1ddd3c1690a89551e121f147824a6d8d4629b29abc26b15014d160e181c522391c1e0288706a4f312e4048522f80ba10ea165d34504d60b2c714d1c712be1a92165d34504d649e43288e2921ae256494991532396469c33a922f26ae38047928f2d1d5a) (ReplayFast.packedGroup 6 0x19949bc917b0f761d7a6a0c6c70d1e0e7c1d2865904ee45ec3d583629a67113c22b8d4096d302444c78dc100f236f42a2857b0b6216dc21985711b6202ac07b809700aa0ea41cf8b69047e09341698d330e7a040c4488913087a10dc339844f1a83375469ac6590d7d34ce2a28db1075234c61558dd9053e2ffa5b4c5b1086603dc2dd84dd012201e46de85450af616c42db84330ae2025c5b48d311baa115c2758d5a9a6315ec2d885b70866024403c85711b7a151404b8b690e8213ac89b498f8af603dc048801d07520e7c2d485b7045e0adc166898f04b2097c12d8dd51b8a197c9c4822b1b720ca46f085370a36304a4c7c0910d0236c4055809700aa46fa0ffc7af0add025e04b81ff025a04bc6d841ff812e04a4048801d03fe36c46f6807700ea01cc7008df71be609746988dfb083a381422c898e883b06fc0e0841c9a6306fc0e08cd31a5e10747024d2f8a8a406a669c1c3037e00dc9158dee83ff025c094809100aa06fc1cf81c1026236d403b807500e637346e08dbd0d0207fc100861f0c360fec6e885451a6224644658d2f05c2334c11d83431bc934c66e08681087934be0248d2389a63772669c0971b82097c3ea8dd4812f0244036807100d6334c46980971c0204b47194cd39be604b47104097812201ac66981bf0252070410081ff073e151491f809100da16c42db80710ae2025a669ce05025a38da04bc39f012201ac1d4806f059a3054170827b17cd0246048809719a6026c6914cd9808a4d3a04bc09119b2334c04b8d23837e0e7c0e081ff0402187c68dc38d07f5325e68d8c9708a6117478b4d1b9dde3be422b8ef4992f325c78e4ce380c246fa66cd34f0121011e331804708fe3dca669c091008a024404e81470121325e2288f3896d738ec15b8eb496cf20f440e4b5584ba480a59cc6590d8e1ce435d86fe96473b7c9c48e6e951f1dd43af42778cb20e942db86c70c921f843ea875e830f022c8bb8048818f016c94280488123031c0c38dd504ee0ea4048839f099e0b4c5478e091c7602ac7ab82bb00ae04c401a8103112222047b84a8f84b209749ac8eb484ef031c0c38e090122070c0e2911d1eae3c7433c8dd5026200d477c845504ed295e1338ed684ef01749aa418784ee02442dd85b1030e1a1c26e418784ee02440c382fb0e8a196452b8416951737dc75e8ead2486389252bc1c3038a101c238803104261afa4c2c035007237fa13bc1c507520bec3a28091037e0e7c0e0813f024e0b3c6999136830f061c13b81bf0382138410044178b7616c426e427789ca061e17d87450b521c0c52b881d0fce295c0c382591309061e17d87450e0616a452b881d038a070c32c87010c8a00c4019841704ee024436983a9037e0e7c2db8187009e261410b82cf0a762a3c35d88551516501c6ae8d1d1936350c6af90c91ac52a3e227848708e22c8c9ff808f10fe435c59c8dff151e385259ccb39151e3c0477791551c592ce67948f7722aa391a547c4d923fe398a52bc2fb0e8a1c0c0df839f0382205452b8a8f0fc204fc1fd8eca964707140e084eb024d2a3e17d87450cb21c0431e841704ee02441d4839f05a62a3c12c825d04ce094c3f08ea4951f0ea4048839f05a60bec3a286590e0218f45478253280e338a547c6bd14af0bec3a28703102a07140e186590e02191401880330c7a1afc3ef82590f8e061c52b4a8b899e227c09f8d2f1b05295e17d841704ee02441d4839f038a07041678b3927fe2a2c7bd8ebd1c8619fc52b4a8ba7fe3b1c33d8e4f14af015c4a38a57119202ac8e38e051bfe117c0454a5780ae46fa20bc7450cb216a42db84b908fa420c21487031a46105a13bc09105f619643a28db114ae1c0c37f863d038a070c322803104ee1f646f4427795162a3c13b8d30951f09cc4c24a8b9b9237846ee83a9073e16a41d285b71b820b3c15c935f1b6a04b40278a8f1b7214ec1978a8b1b892a3e6f08dc90b5216dc027827d1b7214ec35f851d09ee2d9a52bcdc91bba1d1432c83a9073e16a42db81871b820b3c15c8a5704fa4fdc9c48de11b7214ec28e8d6294af061c6e082b91bd220546e28dc90b5216dc6f0898514ae013c10b8db90a762a2e28e83151a81295e3a281c3038a2a2c0184985874a40d4a008227809e0cba0c3c3a50d1209cc81a940104aa1e14027816586fe0cba048c2fb0d8e1cf40c380910cb21bfc1138164913f227c22c84551de9227e777845f1e2d1aee2d48cd8844f1a0c139822682cb1a0c2d8839f0b522a3c41e881d0f8e20da048c2fb030e031c7048dd5006a04c46ea81650122017402b8f1d09b638ea048c6650122127c35d92791df2022c43f90d708321884266916b1e39221602793c8844f16a41d285b72802089c011804f0f1e1924197881d0ebe22144188a8e8d771b1c12c825d04ce3ad476b868f0cca500444280230c91061e17d80c70386071488e8165130a061c7048ef9006a04c435d8f3914ae096412e826716463ad476b8f5f0d1e0af412a937d1c760cc474680570a8e022443f887d21ae227c8ee91bd1eb64de47334a5782ca1aec0e281c3223a3be41fe8131006a2d542668f1d00ba295c04582ad10fa134c44692bf1c752d5679c8f5f145a133478e4a2d80ba45a490a46bb826200d40e281c3223a3be433284cd1e3a0174516866d1a6a1a2c347804f1ebe))) (q (ReplayFast.packedGroup 6 0x38349b08cc3899a3d925c5cd5b038236d402a85b10b6e01ac037807100da051c4698e3f1d723c847488f3d0ae21a042a2929b19862e2c48c80fb23f5356e12c8d5b1ac74d246ec4d5b84d63d4c23a8efd1b6a00748ef890b84b20ea448544759b6a015400e84751ab601d40378e3f1bb204bc6f7826b04ce3d4c76d865f1ac64e0a6f7cdb51ab601bc6ec803900ea38fc097807d1e4211d402a808b10fa456c90e8f651bde19cc7a98741226d37be6da8d5b00fa3c8403a8e3f08ea01bc8958dd89ab711d46da80551d72356c6ec803904ba388479086811bde37fe75c8dd91e4237fc79e818b27fa01fa710ceb91ab6376412e803908ea36d402a83a9073e01dc03d8e3f059a3a4415b812f01162d8c43e814510c202ac7064dff84ba01543408d2f1bdf3a4403991b71c7d356e75c84751b6a0ea42d8839f0b6e01ac038806d11a638fc1668f211d223cf42b882b70a8a356a23ac4751bb2118422a803908be3d4c7908f3d1b6a01ec7488029003a360c75c80771c7e01546f087eb1db5378612e82b706763dc48bb823288eb36d403884751e4136d617d8145009636d47908407038607140184dbd809a12ec8c54db59b6a3d4c6ee84bb1dfa114c6ee84bb1dfa127c6da8f531b7a243c6ec4dbd8ca219cc01c8dbd083137760df81c51b83012c0764dbd80ba240c8ad93689b6b0bec6da8dd904fe36c26dac2fb23be3bf40e080391b6a36f475c805b04ba370479084550d024604659916b123204a44658237055a03ec8c98e3e9b83070c0e284071b7136f66da83a9073e1a2412990fb1b6a1a2412a82fb23be3bf479084551b7a099c76d804b0cbe0dfc1154dbd8386071452a8db9809600c26dac2fb04b2477c77e803903860714025827300623ae4203805b1e4211548f84db1828601040504d838386071403e80309ac700e49c483291cd63da490684d89a8709b404748618416223447f8237046603fc316818d10c135062fa81da9a673ae41328f529a631934132869e9a5b3c9474a8ebd1a5e3d02691c5d307862042543c25d1d8d2a0e0c9879f1d3529b684f83f2931f01f49ac4963838606fc8f647a584ba09ac75a474d8c36080a176c2671d490b2e04882cb1b6a01d46e080731b7a0bb43d2827d1b8a0cec6d8874d1bb20a7c1d482ab074a0e7c1af8097027e2d3a3d2c091003a0bb41d4874d05561e946ec8db1053e2f5a3d2c259244d1d361768091059636d403b80751b8201cc1d4839f0f4a377416782b9150e1d323d2c2ed01220b2c6da80751b821e9412d82771b891e961768091059636d413b80731b7a01d46e080771b9a371419d93031192245c3408055257210f422785450f4a374213bc0290d0609da46bc2b924ce01223d2c65900520e942db86831a590bb604882cb1b6a01d46e080971b620bb415c8d2285db36d403a8dd512c60a0409f82ec8e9b36f46e08dcd0b620e7c1d285b71bca0da42bc854f0686351a176cdb512c601d46e0825f00aa01dc6e68681046e231446b874d1bb2199400e81bf03820bb414c923504590bb66da80751b82097c02a80771b9a1a0411b88c511ae0bb41f78de9037e07043d2496380ea370412f805500ee37343408237118a235c3a68dd9003a34c417847a58c3e0812165cdb1012e024402a80ab0596373403e8dc10f4a4c046ea47a581220b2c6e6807d00f60e7c07b83a9059a370415b87a514da082c6de8db10156015400e89630cb2263c1154a6d9b7a37041cf83a51b8a0d7c12d833b19b9263e18685a90b6e1fac9c483291ba236e429b8de10a36052c01d8a830037006c0b849638f4a02441d4801d12170aac91347a58f4a0b2c6e68259012201f46e0807b1b6202ac04b8055121609f46e2490b856e36f419d92d88f4b096404882cb1b9a01f46e08db10156025c02a8dd50cea46fa3a6c29f05e10bce87a911285971d3412c898f05e60aec6ee890b1ba2024400e83a9074a09bc1398dd5059619ac86e847b249247d4155852b065e08b2165c4331b920b2c536474d931e0bcc15d8ddd055a4e2c6a08dd506621a3c04880791b7a242c6e884331b62025c0148d431b920b2c69989631bb21b1c332873722f6208c3a687bb0f4a37926a0c09100f2007401483a9244e35041554d43812200741d490dd16d30aac99942f38122025c6d8890b1ba2263c1798b69083934ce6e4873d0e8237646ea82cb12c534c614c93ae96d301e46de83ff015601541d481bf073e4f1427584e50206223c6988d330966052c6dc91ef16d134ce01e91131b9134c6219862f248a444c89b8d1d8596375246cc1bf03820802449c8eb12790bce4858dd10c3610cc07b85bb037e16c40e0841d04060fbc26e809100aa025c6d880ab0206224c46c898f1216374400e82f31a3a43742758b6996d210cc33982cb2489347604b8db105e60ea41558dd9053e34725b4d1371ba90bce39e82f3053e37624c7c4331b6202ac07b8097012201540e08dc100fe0adc34091cf02060cc444881b112264792485c091131e370403c8dbd0a8a15ec2d885b7086615c46d883a916d20ab415d8ddd1a62024439e8d33121609cc6ea490b84b21b1c03c8dbd0a8a015401484570ce610dc48b895f12aa3784332826f22f637143a98de512161a82699c68f0d8e1cdc03c8dbd0a8a015401483a50b6e4e2c1988d33086e245445191bd1b72) (q (ReplayFast.packedGroup 6 0x4b5c080473b8d8e20c439d873692a7024c00e890b00aa032401a808b10fa223495f490b88b6116422a8f3921ba3be217ac467243d09de048807700fa01ec02a801d012e020404982770502133448980c912160bd47218e3b1c4a4b8471642f5911e21f48e388ff12be258c4a982f51ead258e75a8ebd25263aa2489c4670f49242e0648093089e1e944c28913121611847548e8112a623248e38d209217244c4c28e091d1a3ad45b5890a922738ec2308e2c921702ac598488f81161a8c6694881a1c620423d2c4b9222509de048807700fa032413b84cd280d09de1cf809100ee0ea403e82cd17b10326049825904ee03243d28181012201f412c82770192060404887a500ea03242dd85b111021372064c0c904b2060416548818d8e09dc12c83a50b6e1e9434782ed26fa09ac78e8e3b1d1a0ffc02e812f0cca06040488e090052007401a80ab22f608ac114832706520a64733875f02964ac41568103111e224444484b312262204515862f26d2022424f8ef910df113c88942ed84d6295a13bc2590b52196413b868505da1b1c39c8d350f9a1f1c40e871589be1bf2176c25903020324165871505da099c76f42ed819209640c082cb0e2a0244176807d12c6242c437496384ce3b3a485c44f0e8a44da437c679019209640c082cb0e2a21bc01a809100aa025c9aa486f84ce37ea38ac7d504ef1c54064825903020b2c048807905da09dc048807b0b7616c403984dc8e2b1c5412c818101920b2c34482ed0fce2a1a38ac2590302024400e86590456032416587150fce09dc1bf8a8710c30ea41cf807505a6094238ac2590cb20604048801d045600a406482cb07520e7c1d285b706c60bb403a825105a61b1c32487790ebd0bb612e82ec8303012c0c044818a360c54613447590de49c221bcf1d08aa3be20c0c665055208a2064c0c904b2122c9a440c9886e032476b82590302096c75a4437819209640c0826904be3a920c0c06f03010bee25e918a819316ec2d880c905f601ac037807100da39ec12f8e8d04ee137217dc2590303050404840c98192054600e8041012103260a38047031609642d885a90b6e029404e8489091611cc0378571245214d40a8825f1df2399c78e80c91e7105462db85a90a6a16c40c585711d623ab47548e550193151428c8c6e8127024c00e804b05f5024e0a88efd0126113c0648f53091611c46ec8f21007201740c0843726f20964139808d26c63ae221bc093089e03247a984871e7a11c4790848b1bb201740c08e6b02a23bf428c87c710d6002a0c0c09301923d4c2458dd908e23c8402e81511dfa121c79e865f089e0e947b491ff120624348ad8887242a3dbc0c08e6b253e096411587d5065d0606049848702a216dc2d48533030103260a880930b5216dc0648dd9091210dc2998181012603246ec84891e7a10dc0a88efd08e63c843398651089e070c1d281c5038239ac01f91e72422240c12c915b25363a4403680310c7608ac197837f035910de04980c91bb211cc790867309123cf40a88efd0ca2113c0538edb086e39ac908900f04b2098c2a185451d723dbc87c8e90886f070c0df832d02fd03260a88efd0ca21a64049844f038606fc0e2803901923c84203846f1b0600c479e8d3300aa1c54735808d10fe435c20d91ff0a264bcc7b440c984d6024c040869902a210cc24686731dfa00e422780c9083905460a88e0d028a36f20a8c09308fe376423e8f5304d6024c23f8dd9006a119c790805d08fa3d4c339844f23e5024e6da801d08ea3bf40a880931c7e01dc03584368127054423a8efd1b6a00740498e9100da01ec21bcdd91e42116c22c8f531e7a47d424091df07522da41d483a504fa0aac19791a4812711d477e8db5003a10dc0498dd9006a25dc706409388ea3bf46da801d07522184049814316d121866da80711e4210dc485818b08ea3bf400e85b10b6e36f4706803b1cd6258c430490b88ea242c77e443788ea3bf421b890b825236f404b44379716062c6da85b10b6e10dc03888d31e42218679e857125dd10de23a8efd171636f470680ab121609640c580f7086e3ae46da80551bb201fc661887d137e2182661cdb500aa021a5c5c90b04b210dc75c84751dfa36d402a801d012637644bb8e0d16f302ac15b8b3190c24a0a4bbc66b12ed242e6b184751dfa242c094812b1b7a38324dfc2c51985242e07b84371d7211d477e8db5003a0ea41cf82cd04ba0adc59d814516d110de0a884751dfa36d400e83a500ea01f40378e3f1e42376422d84591ea63cf48ef865d0d1212048fa8e0d085a39ac7b4812b04e61fac35f8edb065e13ec4858315167905466da81c11ab62e2c6ec815100ea01f403c8e3f1e423a444df8129028a383401a86a3015621fc43e915b178e0ffc02a8437096618bc8b54437831e10da4dfcdb502a201f479083ff00f23a4403a8e3f171637646ad84751dfa01540e08dbd1c1a00d409586a301562cc44df8b4310fe090c259818d16f105465c58dd908ea3bf46da81511c7e04fc03b80731b7a3a4470680351bfd054675c8b8b1bb2356c23a8efd1b6a37bc748807b1e421a040a88dbd1c1a00d4095916a82a305140a88e0c9bdf03dc75c8b8b1bb2356c6da8055031601fc6f78129028a383415b80350d4602ac430887c9bdf2e2c6ec8d5b08ea3bf46da80551b7a) (ReplayFast.packedGroup 6 0xf6484e89a10bea36d40ec8795031615ca6f9c3eb0e62090485f4def8b86183a6f6c5d127e9376630f85009b7b05ec0ea416585fe05f40b24db985764eca6dac3d91055358e1e185d3115642840e49309214d356e11e919e8be317c48cc44298852178c9404d358bea42744d081d9067e20aa430c5d110c134ce1f4812503d134b62f6860c9a4305f43c5853699a70c0453d4cc3837e037485785a703a932862f58c978b8e18325c5c725108a03d25b5ce071c0a16f201dc1a925bd006e055803b00352da62f787fd0c1e44f449e8709213a269c07b81da96ab183459cd13b10552cc61f19048964718141f6883695171e1440d4a7d8e4603d253dc2cf05a602c49724a578ba6072a4c2c72f0f5a20ca4b1c6fb2285252e394864891a7181c103488f90f6076a430c0bf03951d361f5872510691ce63d692168e270fb4966470f80960aa411646a3807219448a74659826e474a317c6c30e1d16ee02d93248aef194498291fe8a8311cc6d844b380a24c3223cc64d0d35105e7eb85fb08f219742bb92db0bb61414939439f8cba11ac9ae807d249245e4165c5db0926488213cc68904f24b4c27d86be84ef01b489041b7a53647a48b74187830e09ac12e8ff0830f3e3412f8f9482a30cec11c410389721bf2080c073036d024e080809302060b2a064c1c3038a223c0184093828e054404980c904ee0242064c18702a203240498095082e2c1a0c3c39f0966024404b818700e2024c5898047192d061e259809101262da403881868967054413b8092883b0d8c86f439f8202234c165814508390bee034896284ef050c17d41878b7616c403584dc8203024c080888f04ee061c259844f073e2da459c82a901210e7e049888f04ee061c080839f09672a1c44f439f830e0e7a20bc12905f6025a1cfc1bf03824fec20b4187880e223c6c18093020209dc54381871d52117c75887e51d8d061e064810104ee101c4478d830206025c048807b00ee024c1cf83a9059a1ce454381870cb21a1c227874509661afc02a854104fa18bc22f80c71e0118be7448de11da515061cf87e50fd60fec0df81c10e9912ce71280c71c8509de4478093020203240e181c5030e12cc2038d8308e2133c266803100aa01ec13b839f07520b34a038a7b14fa0e9404b808b10fe21f447f888d0c5e01246fb8e251cf63b1c2a087e706be3512317c5bb0b6216a42db8e111d7a44543898e948967024c080888f030e12cc06486a30122025c02a808b10fa23fc31780751d5a01242698f248c5f12cc0498101111e1a8c0c380970192024402a808b1106447c43e88ff0cb218bc79280491d5a1a24139938310c20c34198837f06ea3b3a39cc687080e196436387390e6e2cc4324462f812218bc5b444b3911e040404984b3030f06fc0e28a87030e2612259c88f012606fc0e2818709651c5601486488967024c080888f151612cc269862f8122196434180290d8e192439c83a9073e18bc166873709be295c37e462f8122196434180290d8e19241d285b70c5e1d7c3bc93828c5f196434180290d8e1ce42d487cd03121c522a0c0ab0a8112ce02e80c9012e022c441911f10fa23fc43f809107fe223c04981010cb216ec1d485b1073e16a42db8b5505a6252c344807922d618bc33c8e11222a3a5405584b304e64e0c0a58251061a32845914a8b812604040488b6900ba032404b808b10fa23fc3a28b55226e252e2198a8b280e252a5aac097012201d45aa916b0cf23af25b4c0290cb20ea41cf86c70e721a0c32486bf16621cdc269823f05992cc62d8839f074a16dc3d388370fb21d7a543c47d243d258e340927492a72c340b58b0292172434443808e911f007402580909063070c0e28db88f7704bc04546a3812609de0df81c5030f12f415480f282030404081c093037e0714154804b097a03ca080c0c90126024404b801d00aa09dc080807500e61a8c3dd8187020637dc7568e7b006a19cc045887d238e456c4af929b12c6437475841038192024408080750d46024c13b87bb030e01cc02a80970cea20c401a8e011be6040c70893f9228e193c6fd87cb1c2920c60488055012e0324045887d11fe4c9415c809100aa032433a809700ea01cc7928e951a5a24ec8a38f7b0fae3b7a0c3c09100aa025c7048eb51eae00d40c347bb812200743dd890b1e391eee22d89528d47134c08041039c1237cc6fb8e1908b624ea080c2770122015401480970192024c332888f1e3a38cc70080ab006a254c351887f10fa222447f888d25823ab403c8e850202040c15682bb1e4a1b1c347917b0f76090c39e86c700aa16c42db855b14ae20c437e857909ca137c96b4a578d8e00a42d48a570e76062252bc5b1073e0e942db875f102a20da3ddc0930cca024401486c722f61a3c00e8097074a16dc115822904a20a6439e80cb0ab6127c3dd86fd0f1e1d7a4a9c44f08c21e94777488f8122015400e80970192254c22d8673255219cc22d80c91bda45844478d431bf526fe24f89778ca210624a9c09100aa007404b80c90126382471d80351216022c43e88ff12a63a3403c8eb50d02251a4a9c0931c763824048801d1216490c7ab86c7012e01540648035011621f4446915b0156199413b8029010216a40c5893900fe3d7c347917b12a60ab439d81890e7a20c636387370dfa137c3dd87b909ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4da61cc8ef8a6c305f49a24399917a0e629afc29d11314d763328f569e0b3c141d7535987f60f7c10050c18cca43029abc07303594d564249244a68b163485153418bfe07a2999c7b106c54c9685490a6a643371460b82dd18013fc67f88e8ca63b0f8442683faa2170f84885530d8b6a169c29a510b909a442a985c60521654c2685a83f2a607437c77ac48d0a01078e0f181a5033e3bd24adc96712b54c06035806f05994a2e3ff8b2301ea1814345919e86571ffc2f28e0927960cac190928b03a9480e97c920301394bce1ee885507f54ac642b86f10e9537166e292b107ba0fa491a52ef81aa02da972c3c310c1407e133826b04ba407a960c709276549d61e190aaa43f142c3d487791eb545ae9cd8f390c913c8634487f49bab0f642fa916b2765371690f838904223c82176c2ed1baa09a46e24f21a5824ac40948201037e4b9495881292582080493a90d5051a087c0df92ef04aa3c04014872d1e4245ea977c3fb0c821ccc349821d134e427c180817321060cbc2da85af0fb6057c2b781b0a5c70cb43f952c184224ac493a81c1051a4b0416992e325cb28548df52e38d1e095403c8d32a58304949585275a4ea4b041bd92b1217e1cd497152c1a56249d41fd812910924b04971d2e31909426e1ec909aa5c730f49718bcea5830bfc1b092c125bd4b8e1e8909aa5c33e8c12f8fd4a5bf0bfc1af5275a5620a3493a52dd8b460752152c2a5075d4b6e4c989a10be14b667bb9306a5af371c1348dd6a5a716842d284dca5a3124c26e52cd8b721372958c21125614b0617f821f0f6a1edc3d587c5065e46741008715037e44f2958cc1725530b845f44e918bbe3a4294eceeb1ec609b46f55289875e16e405b52858d2601d412951b1a3623f92941c5110b79252e3008985129620e22f9c5f307b217c40c9916aa5030c8c1d7527980da06ca90fd21f189949d609282cca1370a3416690bf01ee1c2484d8d40a4e301b497c9267804206ca92fc24b059d495603782549e43200c790509ba1364eca90fc3ef243d49163d88b22a43f487c640523f8a2e40f291ac129040d48ae8dd92f8a4530a34877521f82524834146820721df0fa487752178f6e06a41b1520d85c6305a769c5df1da5480e0359306a3ff1e643ce91fb90c64b428fad2b12716437c12793b723e701e495a51f18a0a34828f7d2af21be093c03c8574a3db0fb4422910aa3d304a410451bf843e42bc40191bea3cf13a405251e5876e203a8e9c785239f214470450ef8e4e43ba8e0c6f110a22a2a8dfc2ff215e0f8c4028e84a36f1a2c3e151b182563eb28d2c2951e71467e8598188a2171c8c88551998dde450a8c5c3b510c145e635e87f6a2ef3ad44d5516d881e12a2669c39b0746334a8b5d09b03b141a66da906903b145a699491618b4616cc26151558d721d2a8a3c28d07d61c943a68f010d2642fa89fc72501e944e61e69138a2034ecc8808d409e831cd47a0513d900a0a441d74ef98bea3be289cc993133e44c669a8eb4a25701ac05051118f623dca78ec0e91e39442e3008838a1eb21148984f7782423dda864c2f711d542de1ea81daa13f048c94e508383860c0485650498ba60f0c7f881c8a06b44642464f69823e3da280dc17901c9401607d83d51d613fc643b90a69f1b01e41294f5382e605e40184f2587ce0bfc35b88451ea644c43d88f2522961c5c38e8b2306c20d8c38a917b005e06ba7bdc17d04113dde08d80309ce316447384f738c0220da7b7c3a30752041a7b6cc7903262f3a7b4c11900613d96204940e9eb70c0c3af447588ea13627abc32f009e08a257acaf50c913d4e1818779227d3d1e39a82071e830fac8744f3d8f5e44e279cc4990da13ca618080309e4b1e243f74f21a15a0c0c3244f1d8bc6075278bc8ab1d193c2611f811f05a13c061678f0105a53c1624a8497052d041e08383ae9e0301d412a4efd86060eba77cc0fb03b53bd685991849ddf01342184edf805606ca3acc7590c913b6e037824e816b02d414b431d863a0eba76bc60507da20ea769c17d03a93b3e39886489d9721148704ec185224d9a75ec7b10ad13ae61e390b69d6b21e41f94eb18be6076a756c8ab10c13aa607482aa9d4b1c943a54e9b87ca0eba74ac1930be60762748c17d01d20752744c59502fa3a22746c5d301793a2620f85389d0b1924740824b06c13a063d587b50c911c6638c871f0c9139ee17f93209ce310fc2ba4e6f8e361c843244e6b8cea45b2733c7fd227915de231857684f3122c13c41b78d0206da731c45f2215031e12e80c69bc3016c6f04d318cea34c272fc3b727dd396e02d8ec0945b11645164d8388a64c2a0b2c78b02c910a633384289a43177c69044798cde11e21cfcd83073d395632791ca9c8f01749b44e4384c63db271fc07324bd38ee02d93409c6f00fc8f34e3380c24b72434c20f10d10bf610782fc8517083414544918802124246dc40111b537b61df8dec9b6b17d46da45f187a617c252bc3c314ad261630089848a8301c42a0473b8d161cea716c5e527d9389633493f69c43172c9cb4e1988be47fa26cc03f09b1385602892e29c23097c960493980ce24e233cc679057649da699c6031a651c3e332870e8967199c2594d83880e360a706c053266538262f2881c9c0b09fc8024e01890a4b6a6ffc07d238137ee02991a49bef) (ReplayFast.packedGroup 6 0x77c0af54ef80e601d496f54ed8c0e0822a6dc5c523c953662829221098a15c25a0d4db1681361688983290a7135562e285c31b09354e0df8d199e520eba66ac8f50c1d2d8668c8d55124a354a059c281042e437c26e85a5016607525a0cb6129b22d0466a4b619a32337c1738b60a05f0aec15b902ea7e70b6c17493f2a9d742849d454e98bde0f2c4474cdb806a04c466d54e787aa335a65dca4114724ea45254b2f965e0b7465d54e58262031a5a0c2d905ba2d026cbc5c50b8617046cb54e381ba081aa70c4e9013d4f56303923589e2081a822c1d50062168c0af501d8bde0f2c9ea4ff58c0e48d27d4c5b309b9235e7fa90451f52407402b825d11ad537e7fa812f1f51537617182eb17b1536e76f8b0705be2c2a76fc2e314f30ba45f845518bd61542534c0251dbd26f653c8a6905ba26f2a6cc2e105b22d42880c9a1213a0a341f19100a883168c3af52018b9a480474a47778eee5102a39c5dd28e5535e4c29142862f05ac18b85cca9870704a6181e8a9ab07dc58d54d38cc21c021a6c3af069a0b328cfc1bf233d3db67b68c3ca33f17948cf54d1839e4f3aa63d4c70c914ade1c2823d256e2cc2a67c6690f25533635587f4a9870d641d74101a99204029abd4c926ad0d661ac94c2a36346c47fb54cb8cca206aa22d13d288a08aaa64c02b004e049a3acd0b30eb216f2a63c715005a049aa62c6f70f02206aa61c1590eb71d6c18554c18bba14caa5fc5a3235905a60c981689b7b177c0718dbca97b4de40ea4ef987ae3be2a2cc5ff23b54eae1f19458a14b42949d5881aa9030f6ca4054bb85f2431aa5cc5fb1bed528e18294a2a96f06a4699528784164a1c11a54b5a9621e4a03fc1a7088e01faa59c3b7102152c63d4850b0add52be3b087eca95b1ea43d9939aa957177c91049958d222652a54c28507722262379c6f31d51204e1de8812a94f22140ea54a580960752a51c3851ab550f62fd943ca9430f6ca4148fb8926155a1a3c2f9078e513c47d8346a93f1dd440e549d8cca1bf2863c3bb218e1732a3cc7af28f1526e48e87a0a2e30f3c8b84d1b87c2212468d475d8eba1434185549986da513aa2bc3dd28ad525e35c86f110a21d2aa4ac30706c1426e11e83e32135524e11e83e3217d45de1e691768a1f143c3af54918f9e52421a2c2f9068952463ed875e868b0db41a2548f8f261fbaa46c80306120ebaa45c02b004203b2a44d09d13424402a43c5910a01066e14681251661065e0cd800d032d51be269874aa15742ac853816128dd3ad645585cc92b7173443b8e208dbf256c36f48e191c23ad2a42c4d3260d520e42a948187060fea9e6c5dd279951fe42a8d1aa18f05ac863547d90ba346aa3dc6350e6d51e62c691daa8ef264c45483bb21560c4c85348198bc2206298fc3dd1a35206637a87811031450e2f09143103a1b9437a931e87030f6c1c083faa8eb1a1c32454738f062062a38c6bd05014eee1f1823d070251c445e89a91b6a4ecc3ca8709277551c61c083d90bea35040ec80f7031651b6a368b30a8df1d849a2511187ce4442a36c3a31ab551ae1f387b110923dcaa22c75b28895126422924491c30f0ca244317915a238418b4349909243820b4c3d30f3e0d242f8416382c605a4438546984920b321abc3570599519e18283aea8cb42eca31c04b28c3197c115545f860e51763bb9188a8b721348705459a13a268483483a32201515e14690bd134a22dc8805455834a4ed2a29c65b0f251e1e3c387f68b9b0eec2e6816b0391514669990f92839513e1e383f2a17b0f0c2e988ab214242f2880c3d922013a561e88e94a17b295c85e8810a89b0a349fdc3e927f5512e45581c8a67b014c99e5449915642848559447862a429aa22c0210615431e8638318a8870084013809ca8831e1c324543f85561dce025934c8edf102c20285328c4b1dcc312876ea1e30fa48784ecf8e563b3a933d42b24ce03baa1ec4dd287710fc2805419a8320752a1cc6c909b950de1f490ef283a09047b75435a6ba2082a19d14d281950c68a68d32a85f073c848542d87ba0feaa15c025003a03ba69ac3d31a6a22a2a14c5f507b20762a13c7910bba2082a12c3d91a6935061ec8d40a847176c26185b30a755086022940ca83f18140928d330e6a15a496884df24fd506e14980d725954c8607781d49b8b3714990941aa83b0494a0e54118e1203dc1685321a8224c82a0ec72705a150461c39410a73f06949cf46ff8cc21bfa990d3211b8a506e60082e9189945de8bb882ca83305e40b98f6927c60b441268030a82f0a4c9d8541589324882a09ced302fa4242a08cdc51802503e1738be8a81b4e5c11454098cca1bfaa03c24105a1501617f87890ef23a128bac80522e9500639687330c914b064d092c10ffa0f440dd909d134235049fa80f711d60a0c16953ff8c6a3c029fec1a5033e00c29fdc1251a664a2c03c82cca6434c8464053f78bb64d129fac3d30bea36d41a081d8a6434c841ee885d07f53bf64018efca5170b4c166868f04a92d9e3c28b6681eb17940df93cb25161b1c07a52258f0a20f4704501b8bc6406a2c5c5050a7614dc2c59224a7df14342de53ed8bf64b4290bc3e5242d4f263c59194a6c31e2c2ef9360a1234e5c84850698bea0f6484e89a120d14e5e334832ea7131e542bc538380f606ca74dc2ff1d35)) (q (ReplayFast.packedGroup 6 0x3ecc7e68fbf05761d3c32986c307fa018c33c896d12ea483c44a80150211265e135826720761154820452f8c063d942978596879f181c274885d09c60f3c3c58f7b29fd0f3e05980b50c061d24108922909d221742718f652226087c1e784dd0b66293c67a899716c616042bf8d8705d62e4a528d1e11c8d293e90f856f0f662cfa1e7c0b3016a180c3a48a4f09d2084410f92291eca547c7ce852f079e265e4cb8cf70afa33e24cbc5810afe341246bcd010b0234221e7c0b5016613a452792292a3e180c7b2885d0e9208442718747043e14bc7ce84c510a2365c14c88451696235c2f68609127a250c4d088970bda181c1e7452fa43e111459f43cf84222d8ca8f8f9d061a33941e787950fe62c1c1048603038229444cb8dd31f2614bc09681d31f11265e09789971fdd2946983839d055602e4a87902f17b1235ea6f88d6949f13a42718d850fce0e2c059922909d22174271842b14a2293c67a442b80a610aa528c0b5016648a4274951f0fce0dfc1c5885d0c063d944228a51243e111410f8b3f8c920a448b54a51949e1844528893d13422d2c2f683cf29ba2d1c59f4b4b97122d2a67acb6319d3417466f4ce585fe0f94a2a92de99bf3ec47de8fc6971333941718cf494a340b47e3825f1f3d02ce3a184e90166180c05a860709c621743c58a5116c313747bd8b8894a32d843f487e50166163442e80b509d2181c6ff82810412504c0b28a51073633569c19306971316cc2d291130a752d863a180b310ba13a430180b50c0e138c5c48b6109b92e26104878b02fa3b4c8f88539285648b431a844c96c316cc690820896af04b40978f8896ab16cc2d2853681671d1c0598faa968333544d44b399672183a059cb4128321ae410b82810c0602d430380b30f9e1f6c27485970e863d9466f951f2a42078495a4b53a6fe24f2196c60d21a6154a059c4e30e8650645a086b9043213a4428885d0c0602d44228f6516a61de419680b321de0eaca1b40b3842e0a04301952107ca02ca5a9c6031eca085c14087f319be4a9ca8f860309ba16cc2b89521078a1e546cb8b552a124fcc76f8b570afe2d4a5aac611127a26846748d8916aa2d845c482dd1a5533a667485ed273133a65c482e305d2347a66fcf0907d24f8ca7e4b419f5650643a1885d0c06070405a8cdf0fb62d0487782d11a660fa49f183a3075601e4a01832e99bf180c05a87431eca1d2442e941903822d04a2890ef05a234cc8d283e927c61fcca8e83a3075601e4a0281b328060084a0643cfa73220ac67483cf19bd548e9c5825307ca06949835521a60e01e43018f650382547c26e85b90932126c14b8d18aa3f437c01d8dfeaa3b180c01d90d5246f48dc26e551b8bda322aa0cc3f929da1d0ca0c4b478f3e2d1aa0cc7e90fa20dfc1c5885d0c0602d47b284e32a3a13742d985a5093615bca8d8b411a660fa4933941926f9547686a951b85a22d02a8cc5c30b82318aa8bc3d71ccd54562f28820816b1d0c05a5513879a399a05ac0b52247181c89154ffa22614e298bc075262d2946010830102ee503205ac1210236180c0e08a51016a181c0f2885d04124f242ef8ed307460e9c02590b31a31523615c8c0aa5d3087407652d78a124ba23bfc3030efd3f2658a8b21163e17b44928b089d37070474d4a51816a138c27487e91b09293e5b1858117ca2c5c1708c12816b217430380b5040d26de96b826704d63b6205ac4e310ba02d42748749099e293c090812503be079410893170c0e087452881df03ca048409293171f3a26da528c20903be0794090811b038253fc79487c5227a1a5ca464a4f83be0794090811b024a0704303838b06fe1f443f4824f041215d434b821d0856293c794913d2919293e4db8a4f2a120bac4d94a4fa05a3f224dbca51149e0b8c4db548d843e048408d81c1208a3ddca468648a4770ae491d55118bda183a6e0c11d1b8242ea837c3b503954176a88905d08aa41ba7dec4531f79544622d846120a1543e099808529bb53745ef4ae18b8a1704570550d8cca1c1205ac4e30169542e2c08b16937b012c8c849b98afe2c6205ac85d09d2181c46c8209040e049408d812103ca077ca8686b907161d1c2678281042e4644a8590450c8219144de8257016a0bfc1d7950f1dbe4fcc4dc50459ea63ca4822550b840e077c30185970f9e1f6c2bc840b2a15543642e950ca62f4edc98b9364971f170c2e08b8eaa1f3c647038dd31e7e336c79d540383a242cc7a9502d84ba09ac8164fc99f3e3f247de8fb128063f1a91dc67b247554363038207024a2d02a85c207024253faa84cc490afa312aa83cc750afa31f2a7fd4ff04112e265ae8b6f05b62e22a82c3db07ba437aa81c5c70b8617046515501824a080280fc78f10413eae42e94ec9f4317b45aa4f9da03e3e8412f82691f393e8680f8fa104b63eaa941c301074e0c0c94154ffa9fa046c10354fd9e523d4c19754fb87aa4f4aa7cc3bf07863012974c30125d13fb63328fec9b0b0c9c6c24ca58b8a171c2e18ca48eff1dfc8c44b918b8a170c5c84d51803e00740934b63a9f22d8c17582e11aa12d8e5bf82df16c553e65a18ce105c633ca654c5c50b8e170465454f7915637b2a46c2a329193bbe3318eeea8071944a0140a180e2011405050eda1da07629e9c5ef27a60762a7ac045225553ce2f5860ca9e3) (q (ReplayFast.packedGroup 6 0x32c22c900309a6421a065c48509a64002009c013046e1884315877080270dd419c8333055e18941bc87fb076e0b6c06580cf037a004c2e988eb02e222a40e4429f9fd611647f44197a062116481540cd8f9a1f4c3e383f10cbe010404486b912de477c3428fc51f463e2c6f48deb1f96096422787a52652444c7ec8513093e12dc258829f019a3e6c0cb8f9924f64d1418a85ab0a0e1d642b5833122821f0a080c13f03be04022b5c8e523f9065e6f48deb0ad6149a066c0690a8a24dc19d88c3118e2224451911f125e065c0cc83770b0a00140098a2b019a171ca74456b8d023e2c2b581531c7e4c9c7cb496f889e44da3a0c131010d0fc68448fdd08b241fa044c08900a60fc2242d02b1fd2539483e43f187e2113c32f86850d7e13c405243f18cbe1a1422786bf0e821d1402087d30f9a105c4b740898cbe1a1422786bf0e8a197c342844f0d7e1f343e983f101121d04020848512df25bc70084cf16f23ec493f80571dd23eb622f80392062378480c4ee9a0d641b481386c312d1380682d845f20e92de6801845f1ff925be32f86850d7e1d0402087cd1f8a3f647ed927f099e1b0c7cd8f9700be25a47d88fa292d30aec12d867b046e49849874485889e1afc20b84e30859105e20b8fcb08aa418a20bc45108b23eea1f8c44f269102262278088818f176c93d93450b5616d4283875926ce0e8c1ce835f10721f0a044c65f085a1a1427186be8083197c3ea86850fa61f348238eeb1dd20104044844f07e21afc029842d018e3eb420b9043008e477c13c874109f6412c7f29021209a4cac895806d1fee404c096896e818f1a1422786bf1dd61164821922d0e820e7c7e88fe5209a408401a80c687e3022402087d50f9a1f4c823865f00a609642278eeb04fe3eb422c9043245a133c93f839f1fca3f447fb9013204200d402b8b7881131f343ea804101123eb432f84851c021a1413f86bf09f60292044c7cd0faa25a480980591fae3f9401a83f1026202221f8c7d30f9a1f54823896920260fc4821854500b2495a7ebd1df00810fc63e687d500820fc48ef8fd18102133c8d843f18f9a1f5402089692026014c1f8849f00b2197c91682f5099e3f948258ff7006a02ac044887f11120a7c065496980821f543e68969208611ac93f49698f9a1f547e8896920413f4613990f892d31f543e6936312d224648c04fcd806a097494849698d02232c4b489471fed25a603988cb03be097402e929f23fa402419890f280831f543e387cd209e1f4c823903d1f9a3f440208fad1c32240c484890d22b624bc4438fd7025e3fdc267904300ba3fbc8098fdf12d13fbe2a285869fbf01d487c835d03be0964879929f20113f5e3e687d5207a1f4c82387c7209e01047d68e19121a221c01c8fd11fa64084044805d00b2410c809927f0d7a43e27e9c05b04ba022a4b9c68122fd25a68c0902080833f443ea87c70f9a413c81e86570cbe1a14245827f0d7e1d143a0904b209a19e47f28143008119e6251803d12d249a2020c0410a8244ac8218ff7243a25cc33c4fd18faa1f3481e87d3208e197c342844f08be11447d690431fae1edc13f84cd209a133c7fb82bb0d7e150492a84f10e8a138c7f282d12096128c0968b649f4f40fc81b845f1f4d3f3e1b78bea9f9b48fc8274b418bda2d049cc4fc78bde183c89d8db49f8716cc2d285329f8331a460180c517693ef66398c810b0231727dbc5ed16713ed62ed85329f6337fc7d5c7b721a93ea642c881c8bab17542c490a29f4b4fc437e880525193e7e2f683b7079a183c49e893f1292268485088792732203c1f987950ec20dac3f94cd3860650046694f9590aa43627c9c78510413e4641e94d69f1f215c8cc4f8990aa4f327adc3eb10693c9642894729e37171c5814eef8dca4d9a3c6c6f50f1a2082744c58f040136261dd81c89b0f0f5c7d0425184a2093c31a93849b0b0dfc7924d2b87d243a2690c78b1d11143e08e941686130c242874d098e5a469267ac3a923ae024a460c06911812da61ec8b6899cb17d49e848a780d2229a440c5c51101335603d93b4999f31142c08c48968f0ed45a3401589e200525c9cf9d13c12d4e2f68b530c192e262af80ea96c72f942c08be096c30f044074b57877e072a5a5d13927512d1e98481ca968b17b42f785eb199d2cee07d94e6966f17b42f78b36962717bc8af487790ee4ea2527c8ab1ac6295c1d19098937303ec85b49979a7e4b9464c497d8bf615c24bac5ab1f5103ae03d844c804b009400e80ea923743b430748958d2a1922297c93f0c1d005600a91228a2b0f64733446596ae3e4c0988fde879f1304777410993722c4a05ad50b162502ce87c856e802b1d0c3a380b50c0602cc1e784e924521f6c3f4885d09c6181c00a858d16c2547c7bd8ce5065e0e6c1808cd4802b02d430184e301660f3c27487db0fd2444c10f87e5042248a43e7857b10a221747b281d7108a181c6cb852f09ba123c2d98f5b167e19b40848b630a2a00545a585ed0c12250c48d88951f6a3edc2328f8f0c9a19e44be869c912b1944229869d1f823f0c7c889570d8625ac98745158a2a116c2309055112a3fe228acb4b0ffa17b4304893d0a2a3fec8328895825e0aec59d451588aa3c6c83b8fff0b3e04bc28a8b4482132d8c4cb801504d23e942298fa6802b3f4c7e88fcf1f2a) (ReplayFast.packedGroup 6 0x3aac33487c306ce3b0c07fc53f1d66145c2c340a984b209c413d848312b2435c054866d0cea25bc31240a984b204d447f8803100204ec0548e11046e4aac156833101fe042c348856d0f85042e8ad825911fe01249558331046e0ab470885b9100616bc2d388010b6a042c3e1868b11ca4452085c53f0876239471a40ff866209ec07f88e51c5503fe12c813511fe460c4728e4a815304ec138813522b602a421c8eae815309c413d813b04b204d4241895921ae223402283a1074e1dcc1b0896f0152395c07f8eab08da032a07fc06d24224b14759851308ee157c2cb84ef013d02a63468ebf080e01b413b90f327ce11040eb80a9013e04a40858e27057603fa4b7c3a7074209c413d877306c2101c02288051006169c2da84b90c923aac33482191d86136472b827702a6157c97e413b84b209c413d81350906256486b88ff100a16e440183ad0b5e169c400800112de04ec203869106ce15b493f899509721f0c04d86690662261c7598eab23ba3b0a4c3ce11046a0ab44c38e391c5e4774724413b92de000412c827104f604d4241895921ae23fc09d8069150e29bc5bc82b91ab3134c7934b7984b208d419888e494df0eac40183a110020ab416782350d160cc425c87c31de21584328841b1e32144c48091dd1cc2441c795413b84e204d48ad83ab074204ec1678eaf00c6134c713413b9d5e018c713813b14de261a4b7c27104f604d48ad88ff110625bc5438eaf00c6389a543ce1100d238d24b7c93304b225bc1568a8700d208d419e8f2e950f0e9c1d083611d5e077c0d88a6f8a7e45724b7c3a707420d8447249339da201a475348e582762632441c04508e6032a3b9c47324fd1d6640288030972192477d866909b23d7209ac27f04e2096413d895709063adc48181351e3e0bec13f82711d6e0ae415b87419eb2134c71e44b9900a200c202866b0c9104d613f82711d6e09ec40283ab0b720eb42d783a10b4e16d420384b91df61d047b0899506ce192c33482151e7614cc7ae851723ba105401e849f1c1604d423982cd1c7a0adc6ac474184fe09c413d84b91df60ff42038eb71db20964402880307420e9c3ca867f067a0d843a086490c9619943348f551eba1d3c3ac8f590ee621be15b84db1c791dce75b833d07560e8426d82cd18151d6615c86c3250d1d0675b833d07560e8434682cf291a3d6225cc4071d6e3b6440283ab0b72200c1d685af0742169c1d3866b08da26543248f6106c21a3419e82cf1eb20ae46a24483808a20142dc8803075a16bc2d38483080e1b0433589950c9219b434684b9221e44cc17a8f668d831b047538ecd0cea4af2360c407100a200c36086490cda1a3495e91331e051cee7b392931dfd1b063328669090a19d49378ec2890b443c9738f6a89070eac1d086c1090629bc31284851da23a9c26992951c55189633986751d5d12168878485257a3bfc39d8f12890b4b9c24286251e163e047218f490fb63e1a312c33d087a194495c8ef0890b3abc2428eaa890701144028803080a19ac324866d0d16120c753910f008e3aea241c4830972443c3129233008e3c8a312c047001512e677391cb0c9a1892241c4831daa3b9c8b18e551dc5120e88792e70b56120c8b1842d09723daa360c6c122663c9a360c67322663b8475f910f25ce3d9c7bc86c1008e3c0a360ce431e861f6c7bf4625808e3b722d5c0471e7d16162c28e351c4e4fe47224585a2b623fc7088ebf243a3aba2b5ceb31c2238e2265cf1f1df611546eb44c58ca2193c78344b780de011499a44b190ba0e24a1644858ca2114c8d344818a8619f43d1443d8cea1a82212c0670a9e10f220bc6830e7e1afa1f8c31508e90e7e5ac8b4905ca2e121bccdff098a48821abc3a306ad0ce6696881f289d0cce07d85ef0b8a223a157c5ef11010a7e32f86850d7d06f62eb93a2832f124c88b40cf8072195420d40cd891236c2063c3290ee5022601c826d0ce6472495e4041a662151431585870ee225e44994013882e38047e2400381121f3422786b90026000c3e98041018e113c22f91372061010689b902680071f343e980410112004c0668259089e033c7fe8061056e09fc20b8fbb20b604bc93f901706763784119800324a1033e267905b04fe105a066c7cd0fa601040448013019a113c22f8451019e49fc13f8fc4819f1f343e9804101121ae400980cd08a2117c32f827f1f363f1426784cd00ca0cec7cb822f1fb60b4415b84071a963a043608968819b08bc227906304fe105c7e5907524fe133c7d68b78818f09fc1398fa28027101432f86850026200c40286488027033400984cf089e49fc8ef808900821f1c3e987cd018e3a7c72780cf073e3b1c0cb8de900e202420cbc0351bc1033e7a68f830b5216dc10b80511cee14dc24040c7889e004c029839f018d033622791df01121ae43e680cd226e3f8a066d1df0f9a113c0098e1b1c3a08bc02980c7899649fc32f87d50f8e1a143e987cd249210b454384b10a4e13340634013811209fc00940cb80da4d3a043c06b24b9004e3e687d301121ae44b791df04b203340cb805b053e00d400988c9238e1d02009c013089e4ca2009c0cd0f9a1f4c8ef829f006a1f1c32f80410112096435c896f032e21bc24f805b07e2144c2128131010e21fc4418889113625e488f804900260c3411682991456)))) (q (q (ReplayFast.packedGroup 6 0x375c1c582370d02101c77d80391d6e016c40283ab10060e8410a86490d1a0b3c7ac80491192471c4538fd31267117c7b187e91e75229e094812f114d1a066eb8efb00723adc78f84cb0d0224cc2698e3d1c6604bc46491c71fa5251e79d87e31eb924ce75b93231eb108de6fd823711cb1f447b148a7931a38f211bceb7111a3c7c02983ab1ec208dc70582ab006a04c451690dd1e7508de4468f1f097219b402d82c31e76485448c88cb128e08dc71e82ad028a2632446c66b111a48b4705488d875602e448982aa85f7011c17d82809107217c3f7473f889e49fc265442d8f9e3d8a212c513232d0bee35582fa80cb019479b42fb8cbe16ac212842d008e201440184b90c920bec77880390e7e01843f28f368fa71d2479b473f84b21cfc3e68f368e7f3abc797920b1192471c72d42fb8b5e0e8440083a70b6a1cfc22a87d306c20bec35e8abf15320cf43cf8ec9156a1f942b742fb9d8a09641d583a10d721af417d82cf1efa0ae453f47d38e7e11542d385b50f9a1f1c3e986bd0a662acc7a885171f091cfe39f8f0b0f9a3c4a39fceab04b2482c4648917242a3bdc3f28f12884b109421680471bae197c35584b91b9616ac39f886f9bce1f346f5473f9b9e370c12c833d2572103403087e51bd516ae4028803080e51d22c3c4db1bbd14b622d805d251d120e2038994885b10b476684b9084a1aac76c442d808e0a040238dc7085a3b4422a8ea704b2120c341852c89073a9c12c84830a5b4c8c770448384b20bec39f8eea85f720144008737055a0bea216c8051006101c2128ed90cbe51d2212c0470d320a021bbc05b12be471c1194367899e38f219dc4cf1c810c567558eaf12263aea15bc05b134509fe78c8ef71e861a3425c427b899a377a119c46123a9054602d8407100a200c40084b90c92192c334823304fe05443e1855d04f505460a88e9c84f719d402d81510d423a0c74c8e8b04f6256213fc233100620047b08efb1eba1f0c01c808d0aba21fc79d827ba1ae3862119c803100208cc7b08efb0f86117c2ae8f3a8467200c400846308c23c2c77b813b8aba1f0a07fd15b254902a6326869c810f3cec22d8dd280cb3c4c22a8dea80c301846e98f1908aa3bda030c0611b961164778406188a2117c6e7404784b220142dc83ad0b5e169c138827b0152021c11980ff008e04ec2038691132a12e433284cd099e01947158ea71daa3b340308e6a80cb01947598e8b1e863cfc33a92f505724732032c45d1d063aac77f8f0300ca1b0c26789691c5d04ee02383a707420d7c22780450756200c2d788010b6a18942b882b70f8619ac216868b059e04ec13f8eaf1d0e3c9c78c833b0572352c6a384f90afe352213fc4571d6616ac1bb827e82773b5422b8ed0808f113c1b3813b09724ca48b1852b008e3b4475785871d0d011e1b3813b22c6011c34586250f9e1a744ab88ff062a3a9c770893300910c56764827f80d224dc0248e96827709fc229813a84ff1f3c79b40ff8466021c054844f04f609c413f82590b5e16d407f86250af2109418a84830a5a3b447578e871de24bd432889608ee7144c2cb452d889e114c7418eab1d9a4bd419d854f0c36231c8d98597123a39743d1852d0e9e3c1a241cf2f08a63c2a18ac5af0b6a15e499491630a2614ac18a8ee71d8a3a7473a91b51f010c561d3832f0c4a0e841af83151d4e39fc7688e591dc6052c45343158c4a120c73e8eaf1cae3b0c19f854f062a35ba241c33d09063a647298e870c9e0c543a7897f23f9120e97a88c7123a120c2a785879e5646d47304483867a1ffc8d98d7d1ade1e8c3b28e72884b189422782b7084a3c649948ed11d5e3a1c79785472366398429887f288db19ac70a443b899a3d0a119c045046602a2212c4571d663b547a485ab00d2460c1bbc64d12c10ade15b845308ae3bda15bcf1908ba3bc2119c44f019504ee3e78f12821749b415540478c9a193c26280471ed5021e0548087089e0114065408784fe09c475b80ff1e3e1a0413d8ed90152113c0228259075616bc1d087ff10020e9c1af8e8f126e0cec4648917010e0b3471e81e9056e32f46a68d4f07b2042c7b1861f1a92171409a857b084a3e8209ac5c51f3d042e13f82711d6e09ec76c8e8f0676096407f8f1f126e231c88f825906ed03fe0548071089e3362054c27f0152042c07f8f1e821702a413f813504e24bac75b40ff84fe09c413d80a904b204d447f8ed91d6e03fc4418e8e81ff019449b833b00923c7c119886f1eb102a609a915b11fe09ec138825907420e9c054835f01fe19d4708810b027601948b780491c563b8476a929b09b63b4209dc8030b5e20042da8e7f1c4604ec74e84cf1d0e15c403487c300921a2c74b413b9d160cf4919843a8217384433a810b1cfe388c09d8e9d067a47f421dc2351d0e0ae426d8e9682770d9c8c08e86821719d48b791d11dce0d9c8c08ed081ff09c4054813522b639f407f86251d5e019c21c40ff815209c473e827b1d4e0e9c1d0835f04b204d4241895d125e260402283ab0b5e16d407f86910d1a3b141678ebf067e042c759857325d9042e03884771a8a0aec92e8e2681ff042c0388407100a200c25c86491d5619a476180ff1d8a0cfc3a787a30a7e151c22684771d6503fe40188010f860d9c07f410b880e201440188010cda19c425c86491d8a) (q (ReplayFast.packedGroup 6 0xbee3a382f3900a1ffca0486fd0552127c6d9803d12ed0b0e13e800b04e6011c01a8dd70ce60964161891712be4b9c6f187db1bd50b0e40188050586011c005803504e6375c13e814b1b960bcc6df865105f61094324802f254a018c71f8db6884b0904122868f1bbe48740808db685f7096429f843485e709f40058273008e00d46eb806725490b0e0058273008e00d46eb814b1b9609f4339826f1b8e096431a86650cd2086c10c8de3090a256486b84d91b760b0c17940078daa001c90742c38ce6019c88284251b7d052e005826f074e11ec0a5427d801609cc02380351bae09bc1d3844f08a6115c6e58dd3029709f499440358866002c1378273008e0e9c0a58035089e116426593291e7609f6294852b065e15aa01ac00b04e6052c02e82fb09721a4c7b0842d1232221c13e80351c160b0c79d886b0a26229a216c2fb097219b490c42fb801609cc0a5805d1df600e413e887d22b60bec02e84390cfa0d562168f6085f701740a5800b04e63bec01c827d10fa456c43f90d71e76386490a8f5d1ec21f147b1427d84b202320a5c25908b614b4352410580ba478a07fc03912b2257c86b91c712ee022c24f8129026204bc6fe91911c55002e023825905f6052c0058dc301fe3aac08286a31d5d08d60278622820b11840828eb30fc63b0c3eb8ec51caa25644af90d7238e1d642898234820b101c23088050b720eb42d785a704fa3b144ca86691d86041470c427d88c2194401c88030ffe19c48e5921112b2395c86b83270eb2477428994cf1d8508d601c84d91cae013c1938183030a054c73e8059039e022c0988df881ff002c17d83ab0cd603fc7578913245a0aac1c58dfa81ff002c12c82fb0296011c6e180ff1d66116c21984b90cda0eac1d08235006a00dc6fc8e57097612cc761864f12aa255c8ad922f242a4a6c29f8ec51cfa1a2c1aa82cf0202161211ac00b04b2052c0238dc300a608d40948131025e37e471384bb23220aa475d864d229d08d600582590296011c6e180ff1d66116c02e84b9145a022c76291c70d16257c8998ebe81ff19ac23d926d0f4a37e466d8eba8017052c17d804700160e2c11a8dcf0e82372c07f84570ad6374a07fc00b008e052c13e8957046a373c03480fe8e83002c02382fb029609f44ab88ff1c2236dc12c82351b9e01a40248ddf05e61a2c6f391d11b7e01cc8ad895921ae194422991f71182374c0a987e31b76161c6f142f3808e096425c8d831b9508d60058047029609f44ab88ff1c2236dc26d800b008e377c6f5804705f6002c12c827d12ae23fc0248001029638446db82f3046a374c3a0895921ae1f746f191dd08ce372a3a0c3ab0742136c1678ddf0572303a11ac00b008e0bec0a5827d12ae23fc7088db704b219d411a83310fae379c8e88dbf0abe488a179c00b008e0bec0a5838b05e6374c340c7e91bd50bce22783ab08ba372c335922d05e637ea2c3c45309b108d611a91fd0572161c6e7427d82960964352800b008e09f46e5814b0cea0964227869d0c9a1e946ed427d829619d412c86510d39002e00588ff12ae230c86b814b05f6096413e87411192131434048c990061ffc19486690f26144c3ee8f130eb3194423092068e831a0432686a5089e118c3d28f3e8d0319d434e427d85f609f41c5856a84fb0bec3f1800b11fe255c0a58675098a096434e400b80b6052c17d82590016118c230845b04fa0e2c024856b0cf73bc42668f028ad737ec1bbc05307561a0213fc64d0c9e3dac4898f2a84fb012413f400b82960bec12c800b04fa1f747898039020509f612c814b001609f41bb805b04b2052c0058957009238447818e2f09b64bac778427d898a096421e41038ca2200c3ff83290cd21e4c289841b218610f2005c25900b601240a58e110972002c4ab895f238e3f34081868d04fa134c71a427d8296016c947800a820719ac709922d25d63c9a005c25900b6012425c866b00a610140a582fb04fa20142dc83ad0b5e169c698800b0d1626547b38f2721ba3d0c4aa87cb1ef1002e698805b0092384425c866b100a1ffc33d868d0ad6002c39e81028cf712e434b89131ecd15ae72a84b900a6016c34b911b09a6144c72485290ad621ac71a44f39d6e016c7ac80491192471c7e68e0b122e19ac91691811e3d08de02d82371e3e13342678f591c7a19ec024812f1192338c8e392a2846f4c8c94a874082970bec13e8eb7008e375c1d5838b046e3a3c0a584f31df6014c6fd888d1e3e116479d86818586437415544f39266375a0b7c7e91ec5052e1c5838d04fa011c6eb805b04b2052c0b78efb0072022c43e88ff00923d6427984cd1e3d13ce49d8d2f1ec21f5c79d416f9bf6223478f893b11ca3d820a5c129025e04c471e8e0b0162052c01c80371df639a425d921a82971c3c7aa804b0162023443f90d711361a04734814b09e6071c0b785130eb23bec453c4bb26dd1d6626c8519128d13ce734918d041212ec30d84f31df63cec9868e628d03486c0e784bb03063bec28980ce846f0bec1c2838b04fa3adc0238dd704b20eac1d082371df600e4340896912de1d647e9812f114e38f426982ce8eb3101c0238dd700b60964402880310fe21f486b88ff00923d6434686490eb2192c10d8e69084a481a4b7c45f1e76157c88693830c6a0084116496984b2011c17d827d070a) (ReplayFast.packedGroup 6 0x1562278055011e01ea054c00b0756089411580a18cca0aaa047c00b2385015602a80ff011e3bec07f800b111a3832047c055089e118c047826b0866002c1d380a11c1a19ac99e84b922264ca414c82fb0cda1a3424f80a901ae3d0c2368529065e1fa47bf40d7897219b434e9113093e002c706829912b2255c4b288ff1c7648c4489833a81530c5475f86c30dbe02a2050c00b1dee028478380d71d5643546ff8331099a14fc2ae8f031e1619bc34e874f2629035e33a84cd1e061a744ab88ff1c76091a047c0550866113c04780ab9dee1314050c7db1e25023e005933d26521e2c13f407b80aa372c227800b1c1a19ac1d589130215015620388051006015432484491006201420380550c9219b417d808f08c21944227807b1b86133c6db825f12c2384203dc40700160eac1d385b5008a028411491c524ca057c0189393021d0156047845d08c2113c023c6690cca19441fe83a1074e133c055805500f601f40388dbf1b86374c6ed8de31b6e19d42668ddf0d860b1406b8de70fae0d7c02340d784161d3c1a18633119608ea055c635099e19a4332865107fa10342dc85a70b6a113426680d7008a013c02582231ba6376c6f18db71bbe36ec29d81d51b66130c5c4855d0cde1b0c28e84a3015636fc6f38ca31ae62b0402f874f02c618ca06bc635089a133426786690cca1944206840700160eac2dc85af0742169c09d8dd31bb6378c6db8ddf1712157433786c31b7e07a46f3805f0e9e052c06b80b7098605242768201208a0aac11240d78c6a133c2268b89074216bc0f4840701ae13b400583a70b6a081c10081cf02be00c406a82250712424206bc61b0a023a241d385b5039e035c989414b9b6e017c361840709e213940a281499b6e0ff41d585b91b6602dc01e84a3015600c45668149273904ee00580a2811f002c07f808f1bae113c8e140ff8cbe16aa047c45f081a113c0058f3b011e03fc09d8e8f0fae3d8486a8eb706860eac1d084cd099e3d6416b8e3d058a302a09dc7d700160eac1d083a706d204ae87d898e81ff1f5c7b087e31eba1d3c32b83fd081a002c03d910d0abe4a5c95d866d099e3adc7ac8e3d0416016c16280ff066208ec46188c5241e22443618f550302382c09592be81ff169c2da91210a764daa047c081089e002c1d583a1074e3b64047873f00f644342af8f6125761a5466a84cf1eb23adc16b8e3d04c20cf41628cdc811f3b6400583a1074e3a3c01a8eb706be09845ee404790062004348813a806b43545338dfe80170eac1d083a7008e002c139826f011e113c01a86951bfe12e40a5821b1bae117c07f8f3a8437113c6ff869507560e841d3846108ba03fc6e9414b889e37fc34a83ab07420e9c6e58efb08c63bdc07fd0fb1712157420e4035811e00d40058273008e373c78f846308c23c640a58ef0811f00d4005826f04e6096413e808f1da23c7c07f82c282db1d0c79b4101a3f2398207fc08f006a002c13e81311c0609cc78f810104b2200c3ff80ff02da0844352895912be435c8e3875900b2144c743879323f23cac28e8e6082db023c01a827d001604c4701804b025e38d4094810104e63c7c328803904b208b48d19191061a071c0e7849f1cc21064484890d113a221c0b6800d046503fe047803504fa002c0988e03009604bc71a8129020209cc78f86510072096410a9191093e233c352408f820209f4005827304b20e9c2da84070d2a01f417d8669042a086c10c808f025203fc1b38131025e382c21a8e3c86cf04a42038131025e0d9c1d385b51c2e392421ad1a30162073c98943678d4a25644af90d7238e136402c8e53224a37d202cc059046503fe07f812f06cd03fe0948131025e443407f842d899e392207fc0390d4a256486b89771c32127c70391911c71023e00582fb043608543348695020209f4137827304b2023c07f8259001609cc13e82fb0cca19a40808695011e085432580390ffe3d747aa8e8f00b2022c43f90d70832386424f8f3b08de10b207fc2c31cfe016407f9293099a3b82047d10d011e00e47ae8f3b12164772047ce29011d0406080827d006a002c13982591de23bec352895f238e023c0978247899e38ba080c27d006a002c13982590b5e0e9c2da866b09720bec1208245048e1a4c78f814b0ade1a944af91c7011e4db40978e031c6a12ec32c80b10202057c88e43f19eba3bec7b08e690e9e0fc2216cc5f18aa1b745fc42fb900a200c203889485871a944af91c71a8509f601a800b04e6011c12c88051006375c6e784070d2a192433286a512ae25ac13d8dd71bb619bc36184cf261e36da01ac00b04e6011c12c80351bae19cc13e82c31ba61a944ab915b05f6372c25c86931bce10962a1915c85f7002c02380350586374c13e82731bae19cc12c826f0d4a255c8ad929b1b7e01e421985a70b6a1034908848d1b76013c17d86650cd2376c6f185330a2e363421287f685f7011c01a800b04e6375c33982590586374c9088dbb009e10cc206848d0ca209f4352895722b64a6c6df807912b2435c1ff8805100620046f582fb1bb6109455d8d93157245ec3248ddf048a1a4c3618d7b23fe379a212cdd31bae19cc12c86a512ae456c94d8dbf242236ec0a98433081a123432883a10ffe20043a18ddf243a19e46db8db3016200c455e8abf28fa216c5508135156d))) (q (ReplayFast.packedGroup 6 0x209c112400f807e003c3ff880107f2187c42f400f801e010402a800b011e26dc67e4255810e39f2123c36104c24562051c0691345003e01f800f0cfa1e54020843300aa002c40288030b5e20042da80a3048e3bdc2b78f43091a19441298ed504d21a6c3f98a5f1a2a342c4ab86690f3e23fc8bd91fd1d65094e0228ef70ca219f402a85a70b6a029c2998f450d3625644ab90d722b6161c49c8e650c463a2a123c00b008200fc24487e90119028e33e8efb1e763d6424487e91bae00e405182bd1c7a26dc9bb40a39d6e1e541d083a71db20d84130833d19d9018e005805d00ce018c71c8db71c4601960228489238900fe007867d008201547b18f7f1e26194434d895722b6134c95280631ca1003e020800f0c6a0194051867d0f2a0154005803f098a1fbc34d895921ae08cc11dcf851e26161c73c4233809e18a201fc4330082003c31a806501463d443ca87090d2e19f402a800b100a1ffc9bc87e31e2639e4328803f0d3625644ab90d722b6106449c849f1d461bf403c8f7509463874066929d229e37aa051c0650f2a1c240208433001e1a5c33e80550b5e16d40518ef70ade1944119869b12b2255c86b915b12723a2c03c83512242399426c87dd1e8908ce03280a31dee194400786350cfa015400588050b7216bc2d387ff0b6a3b5411981810dfa2dac24f803d04d2233c95e4233814601540328f3f08f2255c76a8ef70ca216bc21987950b6a15bc00582690c3e08ca051c7950e120104219800f0d2e1fa405142338cfa0ffc3fc87ff100234546898d1114ba342c41285c50c1215243cb893d10c61b0c3628daf0b3d028e0058087011b26dc5f54087808a122499d40658f2a1c240208433001e1a5c31a8055001620143ff8efb1e763d8c3ed87e91eba3b6432b83f1009e08a41158087104a01940c086fd1c16127c01e9243083238f44868075110e028c6eb89b700ba4a42032cf3b0fb63d743f487ff0c32002c1d58f550556073c03289b700de0332032cd131a22324c4048609149e24fa007c80510060194007864904661f8c005804100aa02342448aba8467002c40188050c92008c1158715008208ec119824701460232123c055157612243404233801608cc52f82650fd20dfc12a8ec88467002c02082328477002c011822b061a015477d8f5d0e9e11d47348327014608ec6eb40a38912028a11dc00b04670204046c9b714bd003e02086690cca192c33e80550016003c7aa8eff1ed61a6c4ac895721ae456c2c38939243a39b47498e4102a601cc09f8e3f265a14fc9178dda801f019402a800f0b223172007c6c30cd218ec32580650cfa1e5402083ff00aa002c3fc87ff001e36b47ae874f010e20944138f630c321fa476c83f1009e0234488920f041a083c57c8af1044b202440588930c1102363ca83a1074e24e490e8e8f1c7a01cc0a9919d03663da41298360810f2004644400f8d8619f41ff88010d36255c8ad896b1272487400788630e9e3a647248073010e1e5c6c9862f1a2a12241568de304a6099476140879b1e48bc2448de2801f19f434d895722b6003c95240658cfa1e54020843307fe015400585af0b6a3cec77b856f0ca2019433286691e7e3d14361874f0d3625644ab920f22b6082c49c8eb30fe64df474540658ca2015400588050b72200c2d785a70ffe20042da864900ca3cfc0c086fd16d6127c01e93050831019636189af15fe2bac3cb91fa8083021c24380650082197c005880510061adc35486490b5e10cc2da87950ade2bac2a1854f1d16297c12e82671d6644d476a4041810e121c032865f00aa002c40288030d6e1aa43248715004651840208f0b0faa08947664041861a00e404687c70faa010487c8a5f044a09747534041808208961338a5e80833b8c76a8e7f0cae145c020408d861a0174112825506620dfc773826706ea23a404642259d8a097452f414b84c2482a0a4ce6d26f23daa043c0650292052c005865f02c601541d583a1010e44dc1678cfd1aba0b845c640878016197c0b18055100a0eac40183a10e92089452a86490d120b3c0438ec8844b1d24112868904ba3b22112c65f00aa20144018a010c91052e005865f02c601940a587491efd052e02a800b226e3afc12e8cfc829304fc0a4408785723382032c065028e002c032848b29ea0522032c65f00ca086c3a284df0cbe015400583ab0742058c89b8ddf1b860b3c15c8ce104b6021a032c14b00ca376a0a5c65f0866002c2dc85af091638140b180d729ea13720a4c5af0866002c32f81632599035e1d5814880cb372c32a806510de378c6e5865f0866015440288030b5e169c2da87951bd61f942998dd30ade145c2a18d8b15b21aa432440879b8e1f9c6f540659b96015400593790fbe36ec6e987c71bce150c8074055889e015406b80870296444c032421b900a1ffc3a286fc82c71a0c466414b810e035c02a844f02964ca4032c06500c1052e06b80550296018404380658fca01920a5c14b010e002c027865f0452113c1d587a509760aaa0a5c08701ae015400585a70b6a052c99e92c700c1052e2d383a70b6a1e2c29b87eb065d021e0a580d700aa132c6eb8f1f08b201ec043414b80aa035c0a58dcf08ae114c6e9807b1b95052e02a846108b6118c778807b1e3105260a182aa81af113c047c00b269101ee00583771c19) (q (ReplayFast.packedGroup 6 0x3602a800b0082003c022800526f24d3418680891202240c8ad8909113a496400692a481133bec7348519028e4be47478545266218848074005801e15ec02085a70b6a14cc0028efb1eba02240548e8e8113145c2bd84330b5e16d40c585450ae231ba002c00f0af616d42d38533008a015400583ab074219cc26280051e0e04f494d8e990156022412f8ec281570014055413d80aa244486b8e371ce600fc055c2691dc500fe0058233064e00fc33280d720f5001600280ab001e0154339825f1d56145c99840ab800a02a412f8e7c815301140058065828e4be2002c00f0ce615ec2da85a70a66010402a800b00de0014032929b122a247405485170a363c2c72e874f09020cc419f92551d9a18d411940a98a8a16bc219857b0b6a15bc02280550016362c05487f280cb16bc219800f0af616d42d38533000a15bc03780450082015400583ab074201940448e9d1d06150c28b8d8b01531fb404e80450ffe200427f84fd0286217c1c480a8811301bc97c8351027a4a2c76d4065801e15ec2da85a70a66001402087f2800b19cc0078055001648e487c800525360222002c00b0d26495419885b5086616bc007857b21f215c491c879500aa1ffc4008911122a435c451892f0156019c0b7851723ba0014032416f84d23b32055c00b21f248e4044c2691cfd01962a28da10b06367c0ce85c51f8d003e02a800b001e022403280ab02de3bdc76a82691daa3d24327867325ce25644ab90d711fe456c2c382551cca374c1128eb321f24d44745422580d24bd411c89731d160cc429f827682df02ac0328055044a12240b782351bd619cc973895722b60954789423582de0894244808900824a720b7c225091202ac044800f0f9e3c2c0b786a31bcd08960558089001e015400587ff1002089430c82350f9e05be773826d04c6379c0b78ec4846b33fc6808cfb0b8a17b4304893d13424e64679885d19f90896055808900823bac1128263253a05bc7644225815601940448f130c36193c3398761001e015400587ff10020e9c3508cff1a0233ec4ac89570b8a361c7d090d722b633841e983d9047609546758cb3009e37ac0a3939f013d02ae007804106aa3cea051d0d30c15021e005898a80cb003c02080651e763d743e48f6080cb019432880aa80cb0224007800b0146255c47f915b044a08d47718f0704d209546f180651d3224dc0438ec284ab19cc7234235801e08d2129d15b100a200c52a86490d26460475542358fb61f247c340a3801e028c112cf491e8a1f147a840a38ce6022402a80a30d42022400782690f923b9a0b7c00b010d028e02a92051dc50226044800f01461fa47c340a38fae0222047c48901ae0292044c00f1e921f447a8406399fe33dc3b48ce6807f011419394430309003e0208433007e003c0318f3b04a61232031c00f007e19f402083ff00aa002c3f18489011e018c6eb8de30ca21a6c4ac895721ae456c2c389391b7636fc11982350a26028a031c03f011e01040b7805d0cfa0154328928f04f9003e01f800f0112018c047c7e91e25018e3f1867d00820154005808f00ca018c32882250a2608d41308de304fa255c8ad825484fb0154135869e84ab19f412a42618a26194433e851d0d36255c8ad8dbb04ab48bc29f936a844b018c020808f001601943f1867d07fe01542d385b5014608cc29d8c568147194402a800b0c6a19949be80071bc63dac7619207218634c2003c6510e9e1a6c4ac90d712f21d6420d84150ed6001c6ed40638082023c00580650fc619f41ff80550b4e16d47ae8dd70cae1d3c0518903044a315c29d82330c6a19949be8f551d6e082c43186c300c63d62112c5130a3a08d473440a38cae015426c92071cd2144c11a408f82de16bc02a87950b6a10cc2bc867d0016194434d895912ae435c8ad8939011e186c3b98758811f4d246df4089807e1e54020843300aa002c2d785b51e7615bc1298dd301123a2c2a7826b19f1022677b80411e7600fc1298dd300aa002c13585af08661e542da856f0cfa200495e8d0119f2255c3cf88ff23fa33ac1a88eb2807f003c33e8795008210cc1ff8055001616bc2da808f007e3cec2b78ed50ca21a6c4ab915b12723a2c04482691e761a6c4ac87951002294c6808cf90f2e1fd490787470e863cfc3618f428113002c27f91eb0919018e3a18f62807f00fc005800f00c601542748be080c7010476c800b136e096c0438eb6807f023c0078041007e194433e805500c6028c34d895722b624e411289b680c73bac32880550e8e1d0c76e89b71dc219e49fc84891bfa3a9c0a184b6807f19f402a800b257a255c8ad8939007e39fc0328e471b8d00fe02a800b100200fc2748d00807f015433e92bd12ae456c49c86510146089401f8e471bd500fe33e8055257a257c8e3895722b624e432880a300c6209411283ff0e8e1864044803e844b002c0328254807f015495e89590ca2002c3fc87ff100236a46ed803f0fb6378a044c67d14a24af2031c0550016018c3a18e9700ca377c02e808880c701540058f7f1d463b2403282bd1bd6394403180390f75023e7668f1300823bec77b8dab001e19f41ff805500161fe43ff88010e8e1d0c30c8eff1e061934887826912b2255c8ad89391d0601946e5922f0a9a00fc3ed8f06807f1b0c3a7920f041a083c5318a5b14c2) (ReplayFast.packedGroup 6 0x1c2400585b90b5e44ac26e4001801e0004003c04500e211cc09d4001801e19bc006864d00aa002c1d583a10002372c135869f12ae23fc003812b1d55001e15c85ba8003003c337800d0c9a1b4c02a800b0cf200f401f8db3018e378c98283fd0cde015400584d91b7608cc020851723ba001c0008de7126a4a646e140419ba611bc023403f80aa193433c866f0e121b4c005803904d64a4c4ac895f21ae471c067851300ae031c01f8041025e10b402a803912ee127c2bb84d900c6133c70f406380aa002c3ff832700c611bc32c8e3880af015400583ab0556389470b84d91be20c9c83d403d801a01543268679001e1a6400589b72526255c4b5803d00ae0ab415c898f1bf1015e3379277001900f602a8699136e4a4c4ab896b001e19bc00686c3001600f438882ad0572263c6e1403d80160154006929300721c24007895f238e00fc020812f12ae25ac33786c30079012617d8e56807b0eac1d08711099e43ec15c803c80832d242748b42807f0eac1d0812902723f4c04582d300ae00f64c78e26801f0034384864d000a015477886791c06003c949895912ae257c86b91c7007a373c067851300aa0164743803f1e561364080403f80164de473089011e321f6c79b403d800a3bc4006864d00aa002c0a1803d019a3c6401f890126f2398201fcef11e56136429e8e60807b01ac037858480670014778800d0da6015400585a70b6a029c79584d91cc200fc1938533011e41ea007c005001a01543268ef10cf2380c005825f04d63abc9a58dce801b001402a800b00663bc479181810cca380c01e80411e3e01246e7804504560c3400682691da2029c1938f2b001e3982006c00b0302380c01e80411e3e019479380552526256486b8977093e00343a38f3680cb002c0248dcf1fda0a640c08e03007a010478f865100aa1cf4006849f12ee241c86b888b12b228ac71a82bd1d5e097c21e404980160604701803d00823c7c3328055100609ac098804925263c9c39e800d00ca127c7578977120a3f4a032d26309be2952024c00b0302380c02a8a808083002c0c08e030cca015440287ff04361d1424f9409053201046e780491d5e137c89b40498262097402d8fd310fe21f444488ff145601246ac8e34808301540058045091609e47578cfd04b63cdc3f38ed08067015400588051006101c07f80331df63d540c086651c160bec324803d1d6e19b43468f59057201940208dd680cb0974098805b26b500ce266800b07560e84019812b0016097c1358dc3008311cc8e140338112019402a800b100a1ffc0198f67030250247f680411c26377c27a84fb02622d0a019c05500164a4c4ac895f21ae471c01980a9007200f46ed85411c1d02a60198055001602a411486350cd23dac8ee8f3f08de443402380591d2502a602a80450096376c9b68e0e8067015400593af008200cc4df408980aa002c1d583a11dfe3c0c33282fb1d560b3c15c909319c2016c2398dca80cb101c02a800b100a16e41d685af0b4e019439d92930302199470982fb132a00f475f86c11efa040c72a8f7880cb255c47f80651ece199417d8ebf1c22133c722406592b2435c3288055001619bc0328cfd08de11cc0448665001a0bcc24f8039083102260058f3f1bb624042bb814880cb255c47f806500cf002c1d583a10255019600583ab07420b3c032874705563aec2a082b90b76376a032c05500163b2415c85bb19c211cc6f5405d8fc602aa020c8050ffe5432007c65109b211d486b862b2621003640287ff2939001602a800b001e0014006867300ca4de402091532422255c8ad929b1ca6017473a90f92302395a02ec67308490106032866910061ffc007857b00164de498687930652003433980050866015440285af0b6a397476680410ae23a0c0338545253606dc52c89151d5619244518693237a0cfc785404180ca19a440187ff001e15ec0059379261a1e4c19483a700aa01040028e5d00ba508402280cb25f220143ff84ff09ee1bf406b405d8af610cc2468dcb00ba4a7c43e915b04a648547854065801a19cc002800f0af6010421980550016200c2d387ff100216d429984c501123c1c350895712ba456c88f929b1d06019428d8e5d015212346e58063242a48bc18683271e1614fc766825306ea18d492340658af616d42d3853300aa002c67b848d008a0192044c00d000a003c351867300aa022428b8de30152454c74c895722b64a6a044c00d000a015433991051b050036002800f0af601042198055001616bc2d385b51df600342998f5d0a2e33dc24680a90ae23a3c2a28d04801b010477d8005001e15ec219805500164de49868e690a3233dc246804501110016007857b008210cc0058005091a003477d8dd7027a4de49868e631cd104f6020800d1df600146eb8039001e01540058f5d0a2e38644818909121a456c4978887242a3fbc7b08e8f21f23adc72d88e51db10036002800d04d6372a006c041001e15ec002800b10061ffc4db800d0cd24de4055c329261a1e4a006c041000a19cc4db865100aa002c0068665046609ac6f18dbb260a1362006c00f0082001433989b707fe0154006826b1bc5003628b826b1bd61f440038de6800b003c0208055001601140029379014e0224055800d04d23962055c00b00aa01040078045000a4de4053816f0111)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe450f413b879a3e82095c93f0217428471040418082183202dc5e90bda17bc2f5805a820b1e5402e410387120fea080c039146d03fe56a93a914ed033e27380c6819b051404840c780b22802055cabd007228c2044c7930fed01a656786dd14e901861ee916480b301640a38023089e00a404f8059889e190431d8407080a01a40458059018e1afa02cc405080e01a404580c7080a101c034808b019e033405587d90f9a01644118273011201a4203840501fe41cc83890290e9e052c19e867f00c103fe22a906120be409433e874f02960cf4030d49b118d0166202840700d2022c05587cd0fb2033c066825901120164030845520e641c432b80ff04e640a207fc40720e21d3c0a5833d129e230c463900d12f2447c046830d0eda0dcc40383ef10bd02360178023080a102c0464061880a101c034808b0f9a1f640668089113e018401780290046102c828906120be13548128951129e14fc2a7900b202a06cc0d783e522520236046818481af2a5c51b816b1b1103360448069080e101481f845520710226202840700d2022c02c844f0c8218ec22c845f019a1afc0678fa70026000c3ec905920ae022422f8459080e10142bf895104e6408a067c405080e01a404587e700250336202840700d2022c063c7490025022e82e845908c6117c8294069943602ac3a48069011502ae2028407002501a6203840500d202a622884571f65029e3c18062811f04fc168408d8a66177c0bf408b880e101466f40898c8a190431d864715e9018e202840b29810176203840b265d0166202840700c20174031845108b2372402c40699f5e019622e8fbe80c71014203806100c6373402c4063880a101c030889f00b10176202840700c201642038405113e3742029c5ef07a2246a01cc05d007a186c01c840700a6016430f806508a23cca029c039080e187c02984511e6d0166204840b0c2e18542de40558af6183201ec03d1429011e43b8dec807b011c01e8023038e00b403880ed00ba113c280805500b2281402e83c30ba6018c430893f0c22183c2bf85ed0111016602e85d3080e22ac459893f133e1844691845d08a201642518fe70e923fa202ac05d0ba601a449f86110c1e15fc2ce85ed00b2022402a92e4811327249e189d280b3183c2f48058807f00a4011809e807b282c2ed803f007a15ec043c93f0c2101ee106820f1131011e023807189e2286a023c05d008e1604308893f12b64bdc8508d230da622ac4f889b307123a3452789e480df0f541994069936622ac9728a0480cf1c9c30181251ec9011e4ad86450c8218ec323804709e22bd2032c61f1e99014e30f8f50807f101420590e5007e014a031c8ab2142295c2518d2280bb28042748a1a80b7101c2058a4503fe293202cc40708161844307857b0bd617b456481ff15a9015e2ce860e80ab02fc25340538bb61dba01cc61f0c2e00e2024c3cd07e5011e4e58dc515290106507857d141500fe3b08161209100f6202840b1156428493a90a702c21d8429d4039880a3c3c7898615216500d636386cb05a500ce31a863d0e01003e1e784b303a9002e363947b0df900162eb8fa88003002c000933d000a19ac029878b223100363d9856e800f1e2c99440058016000400280070cd608cc2d385b50a6e014c88c40078002001c029866b2231001e00084b9001a1a4c345800708fa11fc02a89b7001e13cc6eb400f8002001c23f847d136e12e400686930d16119c02a800f0d4a255c47f80331d5e14947934033800212e433680550209003e6e78ddf1b8601a4849400d8002001c23e800b267a00148964007801600043358e0d07561e94085400580f60006002800d0da60004019800f1e3e001c6eb400f8016197c07f8dcf091638140b180d7001e3c9a019c001000a00cc78f80350fce3cda01ac005006a1aa40028ed10cbe002c40288030c92099c3e98a5e806b3b4432f80550016201440180350c92099c52a40359da20e841d386850d123cbc1238eae806703fc000805500160eac1d08033025608dc75b403381fe09740338eb680030014000867b000200d400280550016169c2da80330072373c7938ed1010e3c6413486a512b2435c4808e6126f23cac299851702da341a019c0330073001c13d4033801a193400280551b9e00cc86b89590d3619c431292391e5d00d60008699000a015404080351e4e00e401e803f0fd23cda01fcf2b0b4e16d478c848d0a66145c0b68d8c807300140408f270d3205b4005808c806b00040068055001600d401e84cd1ef200e41fe864d0ffe200401f8ebf041619d4132805b1a6215dc4ac89571e86435c47f846f0fae25dc9558cff1a023df436a91fe807f435419883531efa19c43a7869b0aee255c7a1898108de1e8c29f8dfe806b0004006864d007e1334237869900aa002c1d083a71dc209b4020910d006a0d7c74b8ebf19d60cfc0a840418d2a1a4475f82b71ef900fe04080010d32015400589b7008219d4338804721ae1a944af91c7007e3acc7a4805921f23a2a023c699010226dc02a89590d49010634c8081136e003432680550082435c4ac869e80831a6404089b7001a193402a869f12be471c21d803f80aa00e470c8901007e396c7b8842d001619a49bc8048807f002c7668ed51dc624049bc8e58807b002c40187ff0cd24de402e400f808a) (ReplayFast.packedGroup 6 0x98c305893f1156018c4f2420b8af608ec063416f9086451209ec02d0279031e2bd80c6811b2154545405b86f64d92016c05b0bca082c322863b005a1c047ca402d80b605b4034802d09be17ec2cb80c680b70994046899d11ea01a450a802d15c207b430786110af6016a046c6450c761c1450d885d00d22854093802d15c207b465d85ef0c1e24fc455808d142a2b842f7860f127a101c20484e919ca285457085e90bf6183c2cb893f00b242840b7402d83ee0994011802d01de3b4c011863b045909962718a1a84b706ec3fe83d926d108e61f0883482df29ac55893a91579033e439881080d3186c067403980d22854276803882a300bc011802d0bca474c12a8851279a06149904101871a4d6207fc18503a901a601c812700d20544557872709e22a3417189d2811b2b5407f8a77160237b49e58a3680d3023403480390e861cf408081270e1206dc51285ed1cce183c1c883d907a624fc51e8a9b115607c40f689bb10c228ba0a8c70900d200e43a1873d0202399c1eb872713d5040613493cb04c503b62f6882881571c24a89408d807201a40938709011a281451285c32a25023601c8069024e1c240558269143e27f451285ed011a0cec0f682d6811b27c41de8405134a26a485088f51c42203c3048a0b0ec215ec046853881af1e54a5740cd87a6399a055c06900721d0c39e93cb04c6049c3848727144a545c4f5409193a60b84546406989c600e202ecfbb00ba3f12031cded140901762298fd4807f09ec3044039859e00e201ecf89040500e601c861b00ba134401c8001007a113c01f850100c6099c50a857b0e12101c204840b0c2224f44d081010bda339441683c507a609940e09485032e165c0d482d7153d018e01c8407080a178485986bb135a10dc68e403d8002285402e84d1007215ec01e850104ce02ac30885e1127a42cc0e08090807b000402e86450c82134439b80390e12137c01e84df142a15ec322863b0c22018c37e8069037e07b4859835103a642ea034c0d71469018e2bd8a150c2224f44d0816d144a17b44168391140a15ec50a8611127e22ac4eb8861136500f60008a1500ba134432086450e6e00e42bd87090c2224f449f89a1214200f40b68208807b285403186450c761bf401e8355037e42cc0e990bb01fe01a42f6882d07222042048c40708122afc6728a3e80bb191432084d10e6e00e438484e509d613bc50a857b0c8a18ec01480cd028a01741ee81f10c22024437e90bb06a10246203802f0052102c3ff90b30bba165c42a948307f61f5c11c405d942a0174031c2c50ffe09a202ecaff142a399c1e68aa880731c2402c80cf142a054401c82cf00ba13ac2728abf1542098ca89405d819e082201ec03d09d6082201ecabd007a28c201cc15100b2017401c84df146100e602e80590072018c26f8abc80c7033c50a85c700ba01643ff85e100c6210c12d84d109a61cd426f84e5216629fc4e08a3f01f6393a031c5e10ffe033c50a80590e12134426f90b3157e070418a405d82a2033c50a80590e12098c02e82cf0122035c193860f127a24fc4d088ab00c607240b0816f15662b1427580ec80c70e441dd882d152e2b943c88062864f033c50a85ed014e2b92076c1c910c205840b789c481af00e41318101157a2b4c2f68e6709d6183c1c889d11d5a24fa048c151146901761678151019e285413187090c8a19040148023005a1cdc26884d3067a1ffc02e8327066613ac52689d3146e03b42f7860f127a24fc45580d727be0d0c030809104224dea02ec33d0c82191439b83dd02a21c24a428a2507ba033c50a8263005e00a42f6860f127a2684414879500ba520c0d9433d89a2144c0a880cf0e12179c0808333038200048594333819e2854131832709d60cca080c101160105460678a150e120b3c268816d067a09a40a881ed13ba14545124151837e0b3c26880012166177c0678a1502da1c24322833d04d218ec37e840510be0d544fe83b706be01a4842815120d6146457285ed11010d7e16784d102da19143208737067a06fc00090b303a618ec37e90ba86ab2ab4a898b0086a717b42f78a4c86a324f449f89a1214232ec9d980ff16010d0e203840914ee339451c433d8002099a19dc9dd27662892199c2630bda399c307839107b224fc4da8a271d5a2902193c0cf142a016455f83158a2a28fa17dc5df0edd0bce275859685af00e44eb42cf824e286a162c5bf04c606fc85942c3a7b6173215bc83d2221049e4228601024d09fe4908942844b0fac1124127a77e101c0148409005a049a13ec81f07e509eea7b893e824f1c8c26e84f114fa049a12dc1c104b509e61f682d484cb0994513426d927a427474a42698b8a170c5694267837e178c85942658072292a131c5c70b8628ca105c8571c124f2c37885e503ee082ca5342618f0a2154704425f81ba42ea12dc801261509563788e2c84a71bbc71642478de2206a11dc6b7247908e60d68578846f177411ac857259d089639282d28437215c2cd40df8bc6037c0ea420b804600b47c7885701de1bc49e541ff8bca05140ea41b786f64c6a0d7c5e116cd06763c2832e83030bfc1f3933282df101420585dd0a6905b63ff81bf0bca42ca0b1d0b5039105460e8901082970bfc1bd832e82930bfc1bd83db06bd050e8688610827f0f5c5a9413d93ae)) (q (ReplayFast.packedGroup 6 0x17e614686f284fb09f4306446d908211b22fbc6fb23b117a63ff83ae8b0f161ca0545d59b7235022e9c5d1168d16ee00a8dc48b6f0eec43045b18ece1d9431945af87860dbc1f945ab899a15ba177c37d05dd16262fc884a8b0f23dc84e89a10aed16161db8eb9101d160e99283f28aef3504a0893b28ad71714306454f8a0a1634959454d8b8a183a18fc1e5063d152600082ca8a8b17940ea4543934223ac159882c8a830aec15c8ff2839b22c40e6453d8bd6183a29dc565246d14b61c286bd0fe514ae3c193448673170419c45298bfa51e2292c5270985148e3e085688a331b8428c88390b42436228cc39d21b2169436845178f7e11ca22bc36d2975031e1f1828d05a606fc1d78305060e031c1b4c0d501c600c21afc72510750bbe11e912885db030405f8c98838b115c67a8145055a0fbc14c845719ea00041ee9083051a0e94025836907f6071419782110fb20d7c980851702da1f1417782ed272e149439a87c50e1206fc2d883a50b6e070428c8523197233c46878e95116e358c42a8d168a4b16c42db856f0c3a2362291c7c50b6216dc0e0852319621e7c65a87db0add0bbe17680931bca3d7c7968ee508b619cc887917305dd148e38485b10b6e3754a2b818b0af21494541852319dd149668685238efa105228ccc95191a323c6ea85f3031615e4648445780020f7485684570a31147616983550599115e10f804b08ad146600090af07ba42b41468211043a146421e811d2515146e85e893e8a330a341ee90bb0cca3bf420a89a700ea00a20e2c28d00020f740e2832319ea0eba0e2c3dd051a000419183af038a03840e081cf249d145e03b807d059907161ee828d00020c8c1d781c5039e0514974451581523eba27ec39105a513ce3db92b689b329b40ec44d58ba202fc5a344d18df63aa2265c2951ddd13163ff82ca897715fc30842fd85fa20da22fc5eb08bd12e628681a10ae512de015802708a512be3df87b904c905ee2f789b881cb17940bd80e48853124c37d90b901d2137c21490ca894f17b4251c5c110e63882243c43f12f912163d7877508ce11ca240c57d0a06182c9568522818f0a34063447f851a439c063c2cd018e42ea23ec28d01aa04749d841638bf2213c1f0883680b70ed40b1805a88f722ac85090aa88f314dc383853288d711ac3f9447584fe1292239c5fd10650bd62f293cb1c12118ca6941ad8bae17dca3987830baa06b49a9805105e911be45590a124ea42c4407446d8bf2175c41b82fd1071119e397872904c90d4631e837f05fe18fc31a835088c7527ca6290d9066b1b9c13242fd8d164364363818883331a0c964414f829e0cd417e88a10331117e2e0860c803749d400d8a5688bb140c2f58552827304e48c8404d809a0f3c21886671041008e011899088af008c6694453804653f2228c023167d1136011901e887b008c794443b8046411221cc0231a3110de0118d52886b008c7a9443380463e42216c0230eed109601193fc883b008ca56441b8046450a20cc023280910560119400881b008c767440b80461c62204c0231295101e01192d8880b008c84f43f180463dda1c8c0231ed1041e011810686ef008c7b74373804646fa1b4c02314f50d9e011873886bf008c41843558046498a1a9c02327350d460118e848687008c737433d80463a0219dc02327cd0cce01193e8864f008c9f0431580461e3a17dc02321d50b5e0119392859f008c8c242c5804645ea134c0230ef5099e01184ae8313008c0c4426580461922018c0230061098e2fe87af1065033e2e285ed019d095e43c9498847715e43eb85708417010c8ab41ad8a0a162429940b180460aac058910282db008c1f1828d215e420c0e28cf5009600c4a77946882a3111495a41278cbe1afa082cbe525e22fa2064d5091899031e011866524c5029e01180c880e300848dc40698ea65252031c36b2755010617e88ea807324a44914023804601a450a4023824e275c01c857b00460bec0208151143501060318039059e2894063857b00e2287c57080411f3e1af452f82eb139d010601c82cf144a031c031857b0d6e3e7a011c0230ec2018c01c857b059e1e143c58a1f144a2b842f691e5132626744d088f52732041402040238ec218ec323802302da029c3c940238ec200e430380710046029c505857d035a283a053c063007215ec16780a7144a287c2f685c521c647920d6c5ff040d00e601189fd00720b3c512403980e226cc01c82e913c90546038815110a2466201cc2e305d606b430889eb13c200e4a4983cd129221e450f89f7076e0fcc1b6821113e106b60938039035a28d4a4b8a28835b095450d413d8b8e34b440f805a824f181c011807125ed024608983e921cd019e1f4916680c7008c4fe405b876a012202cc93d0c2100be42a89628047008c50d402d87b6016a014c3dd217d008e27880290c822174a40802d04ae008c017838d0d725384140402f8052190442e9481005a095c011809d00c62e4c320864510ba00b4323863b00c601a49ac81ed298e00a4a40802f035a0fec1cd8039080e008c35b8a0100b2000c3ef92b50b2e46541154063804618ec1c4822a805b00b4a4080390c820f74146931f1e0100b601689d7005a01a450a813d14363e3c42b812700e200a40118101013a082c03185ed06a62994033809080c7) (q (ReplayFast.packedGroup 6 0x247c043400f893e179436893cb1c124f343698761001e0cb401c80f5067e290c57385ef072d00e624f832d07fa100c200803915c50cfe330848486631c7413141958bde0652196c6d104862b6c2e48aca848717042e18ac2832b06ec20084030ff6171446e893f0ad505f62e586de80231b4450989d5002217042e28a09143a191c50c40b182fa028e06f820680231b4450983ff080600443ca80a280231b4450983ff08060044051c55110ea2504a794011802228740588a23107a028a058c6d1142617ac29f87fd0162214450c40b18da2284c9e6870681471b4450985eb08060ffc07a89db1ee60f9c35289f4802300444fa86d1142617ac20183ff0146154c0c9833f13b607b41ca89fa802302c43fd86d1142617ac20184010662090c39e86310032004431681d7032a22944c487a081471b440518a1284871b441968a1281631fec3688a130bd60ff420183ff0f3e27d40588a090dbe27bc1bf82430316116449689270a42147c0b087612721090e17f86d114260d8c1f2866313b502c63688a130ff617ac20183ff02ca27bc1de873f13f60f343068395019e2d4c49e893f06e21b4c49590a113be154c407818b0ec20dac38486d1142617ac33189db07ca177c0df83ff0e324ef44f4836306ca11ac00082bb05b60de41d183050486278c0588e308e331b4450985eb0e31198e20184010cc51cfe3688a130ff617ac201840103da1cf64ed866383764c62235c3fd07fe165478a846b1de50e562e283b707290e5e1fe840308023c447869318872b100c200827d072a0e5c98c432d87fe100c2f5832c809b1794026854500a212cc21886632a291cee3f187e910391ce61bf93908e33100c20093188e0f1b441fe840307fe100498c8f0d1e963cc423485968e0b07b452146f395f64ea453946ef888e027a2a3c5471b691b7e1fe84031c421da44cc46d189da286201cc4a50072147a236c3eb08d91b2617f92168d830edca0546bb88060ffc352c1930aa624c445f8e948d4717fc9a9462b809e0612265c39103d111860eb81c72199116e212930688ab0c1485d804b00611126224906708aa41e2224c46108b6416a0cbd09d13421752072c4930c5603940df85dd0ffe16f40cb841509961424132840528364b4422480308d4306fc16584930c06049469985bd032e506c28484150c5e4e0c968469f8cfe1a7686885b68d370a341a19155287d1a66378883f27951a4e2e795108d1b14d42ef81bf0d191a4629a85fb0bbe06fc2c685050ade1a3622380012442126424d84268d130f8c9de4685882a0812340c5ed0bde332233fc5c32a2119f61c48f890305001e003933c8cf7013ca30454d8bda153233cc11305a108e642482388ceb1e7c09d46738d8e50e2338c6610cdf1b241324667a42620722ecc7af1dad14e60c59388899342744d09429271e36d2213c42d0cdd0ea6282858d23b63eac2b84357809e14e2049c0930e4e14d42fd8357022e109a1abc5050b1a0b441ab90d501664d4a1abc2d10b1a1edc1f191db05a64df41ab83a90756132229ac5050b1a17ec222800c89930a54a2e8107085a1abc3f94427800213b408e81230992109c10044c98a0a16342fd81bf0bbe19bc17d9221069e14d424c856f001a2512102c23f02460b42049c093071a13b4213923481271c9c26482d1047e1ae42ec87b70f66109c0498d090e9613b4278842d10ba0004102858d0bf606fc2ef934521e65362049c6b90bb2163439387a909921d1c00087f709da1b4c04982d1047e1edc3d984270bf6199c33885df29b119c633083770a3a13c41ee82048ccf14142fd856d21e613749698535093225145aa44c98d72109c28285fb022e199ca3786d3000213b426480930b7a177c1004667824604742ec87c50cce19be2ef82fb2689199e42d885d022e109c10245d98d72109c282858d0bf6199c4028d0909321b4c27880930b7a17643a387f48bb30e342ec46678a0a17ec2c6856f088a111c8ed86b9084e10b43f987ed071a0e1442d90f3268a177c10144278e4e16341f48d33024a13a40d381a10cce1ae4a0e82d327c600c41208295085a109c13787f2884f10b42c685fb24fe1ea426e842704c9199e69994b70a0a16342fd80b32839109e2138fc281674354059441b90aa106a32cc5e11041195e08f811900621094a5146558d72011414046518cd608ca327c7ab060e0d8a283c5dd0f06214440e41978a0e065a325c65f0f0d19263f880030fed191e3c191ce8c8b008400e81b28c831d0c42f463b83860b5c67a462f884a34ca23fc3e3051a0b3412487ff08fe0b5c0e1946688ff1ffc1f1828d19ea44bc23f4621887e492a22ec5fd0f5e20f41f58836868f0ec41a3441986fe106222cc57d08b90a9600082a481531164054435787360d5a15ec2bd0c41146641f85188a57177429544b98bfe12e21afc3eb06bd12de01084b683030dfc0c0462b8bc21e321bbc39d06ed18a63748ec0862f0efc18b46258ffe467a1a6c3e30699078e1d481e2868f0db41a3462394d2499a20cc3e308311886347952288a3102c22843a5874a4a0a1a2c3b106890cae0df832a86e70dfc1b9407f824201fa1bbc3ab06ed0bf62fe83e102df210c17e816e8c3f20f49e6461b8b82186c5f2461d907e466230dc12903ae185c30cc6071f12081a30bc5c517d918561f0884905a9) (ReplayFast.packedGroup 6 0x21b22c5c28f084913e6204858b09f231ea2c5c58b189610246328c7b03f616245d88c7f03ea2f34a2b804717fd162e625840918f6138458c8c1503f62ec4632858b25ca22a484e910b1df231fa2c5c1f51799154e6a088bb026515461c2946c8983211c87044098982102458c8c4b0a6331ec1718c152452147e1748bfe83c70f9498381e3084a16e41d592ee80af1b74060899b133a248447a8057095513f614683e90382087c77e821d06860b4c27e817321060c042da94f08a33406c17f837f27224e7c25b84350722506a0f1c42503c6144624d92ee898b1c248bb44c198f213048858c7a8983102458c8c7f18f60f7c26081ed1761130625f8c290d3e138c63244bf90ba040a25ac2bb026510262048206896700241e083d90b8a183c733893d127e26848508db516c220443a786770ca61b5c4a6442985fe358a204cc7b0812442c63f440998f231ec204820108520a341ee85f9096a2f34a44893d096512d62fc83dd051a33346cd9489127a19fa214cb1908522f3460a8ef9213a24f427184b38d263192242c85d071a1ae43a587ef0da61d844064429963233346b38ef9213a24f433f84e31b35102663d8429081111a64b6930e88532c6442e931f17fe0b9c5f3440996322ffc16e8c1488070d4c22a44018bca08d21fec60107f90ffe41e94c507fb20dc3d3840882b3056403c81b2872f0e240e243939d6a24fa1afc98508c50cfea3b94a8865b179437d90b9092610a40748f1d0a62130a13dc3d90ffa06ec84e89a127ea23aa0b8c28d09a1037e49e8dee810f09ec6f7403d8ba20f642e98d3520dd006645b89a51b6a50a43ca818b0059003e42e94808013006400491ed143100264ed800f0ff6002450e400f801e06e419f85c70bde037a00cc4011445002600481d70802003c0e386d1040618545114009867e002400c835e8013002400cc1d7001e071c368803c8013003c19f85c7010e0e4c2f7860d127e22ac0e48927127a24ac40384010c62100c31683ff065a1aec2a887a11306226c4bc80090b9a2b8c15b8a9c8013003c19f85c70c620ff400c80090806189c0b8876d0a3d0cb6200800f067e171c1ff8aef065a20f45b38a8b072e3cd47a78469097d100619f85ed001e171c201840127ca14ba233c4852882119a256c42d0fde1abca2f8264865b2b5c548833f001e17340b588ad12520cb2252c7b30f52099223ac293084911ae28294b888b3210c40e44338e2e146207ac83d01e907fe35e838e802317fc19d81e8801f1b4450989d5001e004422c8a1d06be28242c089ff03fe28621afc35f141107fe1fe83ff04a62144199804d0882416a0abc6010bca1ffc0df883d086638249e5898508c61dd43c08671090a16f4288802b0042055c2a281ff01dd11660088459143a187c51144598022003c50e85ed0af60e548a486d3141a15fc4ff84df14060ff420085c308ea37ba1cad1490ffe177c0df85050d2214d491093f10f5219ba1bcc5050d221a348d7897c86bf15f4506401180220d7c51189db03da07ac4fd89b105c627a45c58a1886bf17bc3fd85c50376037e20084030b3e43fa008c00f0bda17143fd857b08061004307893d0b3e06ec4ed81ed03d627ec4d8813514320bac35c89de801f2754007833f0022037c2e287fd010e26c44ed81ed13f60b8c17489e913c648a450c40df8b8a1ff40f5808713b5004600880df1419090e7c7820681bf003c19f89d501be090c0f689db0ffa06fc1af84c5010e1704504435f94061ff42e180868487275406f800f067e06fc0f68a4904862b443fe80870a92170456f4243801e06ec19f85ed0ffa100c20085c32631037e50e800f067e275406f82430ffe06fc165861102c224fc493832d09c62b72196c3fd0806170429042438bda1ff41fe84030802280c2e18609127a24fc2cf891f094a1b4c9e5951509661f6c77940df93f60d7c4ea87ff067e003c0df82430596037c2a285e50ffe17b43fe81bf07fa100c200832d0c1a4c6449f892706f254543b0851f15b90de61fe83ff098212d477985591dd9090e007833f06be27542a280b90bda1ff41fe8403080214ac121804d0c1a4c641cb8ef3127e1f6c48f95150da612b4634435f93aa003c1af833e865b1704196435f8bda21443238253048601341cb432d93860cb478e82e914e106561a7857882fb15142f2858b2a29003e4ea80110da2003c511817d032a0d7c573861515490d7e3fd85c506be2a8c043870486bf18549e18aa6832b2bb430a8aaa82fb28740be8195067f1b445094195832a0cfc3d7835f2786291a1afcb23108a07ac4e6433f948607ac4e3417d867e05f40ca835f148647b4574435f8f5e0d7c59188450ad20b8c544435f82520fbc368820682fb06fc3688acb15ce1b446e28a93100205f41658ada867f1b4419f8ae715d206544228a43227e0b8c542433f8da20cfc9e18af2867f0654308893f21420b8c19f8a4715123d04379433f8f5e17f41af8845164628ea043c403080206ec2f79318807314340d0817325a9003e007883d10a22bf2007c6d107fa100c70493cd0ec2003c57b8ae30b82147c493893f0da2184457b400f801e00e4563861d15d100e6704833f2795003e36883fd0802003c41e8af70b86021c57191490da600e425240878b860ff420184010072129436995150ec2147c95686108073)))) (q (q (ReplayFast.packedGroup 6 0x84c86f838f014a3e743c7cb6308c91c1e3038255290e179430382070f561e3c38384630f7311143d985748e0f17fc2248447088a1e3425c87068f1b1ea43e2878c8f1f181c10387ab009a09542f281a1034e1e3c3d087b908c6111428086a91de91ee6303820703421eac0d3878f0f42013412a85ff0eee10fc24694b10fb21aa43c647ab9b7a163434887ab0d191eb6376841d0ae6142c1a987930d4e1fb2265c3e909951eae0df81a1034e07840ef833b06b20b3c06a92888f0f141420e8fa4889315d4a5887c50f661e320c4c607040e17fc0df81890bc63c7424987870a9218aa02ec44900b91dee24985ff0ef61e1e28680010b791dee2ff868b0a92124c89384c3099e1be437484a50ae91a2e2a48493000216f4285850d224e130c37c86e904ca1114968868b0ae91b3636686288d7f141421684a508463ed21e7c1a703be0cec1d3c2cf259506261d385c50b8631ac0c483958b1a0e521d3c1891b7a181c10383a703420d9a1d3c1891b7a177c2828607040e17fc0df83a703d20e6c1d083c50b7a126c1e7844700620bec0af43cf8a0a17fc35185790af61e547d043a7831236f42ef85050c0e081c2ff81bf1a66046c09083f105f6057c1d38787032a0d3c3ca86a30af6361c6064189aa32181c1038189079e07840ef86bf0ef506160d381a1059e06123abc5ff09ba4b4c24d81d50da3038c19d46bf834206a42f685ff037e181c1469229030a217c109838f0d7e1e5469587ab0e121b4489d88288d7f1d5c2af843f088a1fc43fa865b0d7d1eae0558d2a8eaf00041d7830b0eae18e431f94b10fde164435f46df8a1652442b943cf83120f3c30382071a66062436f47a785c630623bdc6df079f30841e78c50830b068419d818501aa07542d280b68313181c10381890342069c383c7070f1d062612a8607040e17fc0c49307078a50ec3b5c5ed0ef61b4449e89a1105a1dac415477b8ef602ac4ba41898c0e081c2f285ff037e062428683f101c618ac2a241898ffe0d3c2de8571032a12640c447a58efa09923d0c0e3008615123c7c185006203542a2478d866a54523c3c34f0ef51b7e36f86f28efb142c3af477b92fa15e42bd879502751dde30385008d0b0854342477387625262346c5050d1a25f23b8c6f121751dbe18285e88edb17ec4be91af0add1dae3ca870925691d9690f87530f661c7c0a84753843e11422c2cd97191630c42c28c7686f316341bc4017934236d484e861329b652cc360874f0ca6509400b474185c63072379c2e3181106263d987cf03111b7e6cb86df05c6304a36fd511127e0b8c8508e2118351b4633f8c468b0b04ac307451186da1da42c244d18e4a3cf225ec2cf075d0f3e6248c4f0bda128c2748cce86cf0fc40d3832b86760a9e1678510852f2d7c16f8b3c82df106c2628c7b0a3e181c00f816f040108e620592b082df091c3ba94c523821bc41ef947f07f650fc3f0829125621c7c132415d8bda31fa00fc01f098a147c13085e510ae43640ae870f0a89057600f84c50a3e215c70485e5046a2212099c3f5070e4e0200ec027003a0612015c3670e3a08e200fc4c50a3e179420d90d91c12198458c81fb19020a5c00f8545037e1ffc37986d101d20a9ca1683dd0cce0ebc195851d02de1d945a280f7017213142f281bf0a3e1ffc58c8f8929421cec3f083cf00561d5c4a1944302ba225c1a78133091a022c62c416f87ba05ba20dc51f10aa131214bc4c5003e151428f81fb0eca179458c88551f2a4c7c68d8c81097a1d020aac68305a101c60df828d0c5605542f4401f8a3e007c0e784c50bca215498f94bd1c11007e28f81fb0eca131458c801f073a0f84640874109a21b7a015c7530c1d007e28f81fb0eca13143b7876d0bca06fc3ff88551f1209847ca841b10323824372802b030a007c038829709be0ebc2cb875707061daa015c02b02aa42323b6cb190a3e1d940fd84c50bca05bc3b6476f96321d94262851f0bca05bc19681fb0edb369c3a0cccb168a1db43a0860f0b8636723b6c93d213a05ec60a476b867a3c841b2416f8c0205ba3b2c1ed0a3f31ec276851e82af4f340ab415982b20b3234dc8510de2091ca6287750d35182ea62836684ff170c2c0840f0c1609fc25447598c5209923a3c3671eb5147e3a38c4b0a3e2c623a9c5c10b8636523a3c209098a095463d47418cfe319239fc30500611cf641e94c508c6527c20687ad1eb51c6641e835e8e231c4ca0d84248c5f11f4317870781c6013c2a243358dee0cd2382d4851dad095e1d882568df737cc39283eb0d72211475288350f4e0d4a379cd0b05ce34e236fcd6505ba34e2368cd6505c2342a349d2e521a21a4a0e5c3bb03951aee0bd909d127a1a962f78dee8cdf18e4961429f8fe20a7c3fb46638da645822d8c5b12461174e42693be8b3f236c2e945898b3e174a298c5c50c1e433c9d444f98bde21ec0bd44c598fa2c6420484f9098a138463244c58a622f342e783b705d22ffc1718c1518f6162463f85f505d62f9c84d8c3b227252cc369885b04221ae4614874b06da1312319c6b90fdd18c6388926b0c1118b61e683c71afd189e329877112f6172230fc803225d16c64b38608801300242d8401b8012006a30ec00910e1005e00480168c13002447645d3801223c22e8c009241d172e00486328b930024477459f8012) (q (ReplayFast.packedGroup 6 0x4fba009c01329d9032e0c480d9006100564a98b168027004c3d786910029010e2f7888e802b004c06580432786181c00a8f1d0a01005606580130c0e081c0a983ed009e0052021c607087e081c2c887af0bfa0fb402140cb80261ebc303820707da1c12021c1a90d6212e40df856f2482168c0ea81df0e0e05e4a58804306160d5200ac367080d004e00980cb002907962f287b30f1a118a0bac7a125f1032e12a8b1c802b004c5908607002a081a03bc3cd127a44c44a44015802a1eac0098b1f01960054009817517220cac0f287b700764fac0d4924b0972168c03b836901fe013c0ea41e5802605d45c88015019607941db83cd0bda02d413e820b052d0cae1db83cd0bda15ec09d80cf04fa1e54369836b04160a5c01d81a9242e0d9403a83a3060a0da4155429796f6129c5b8420b86da2c32065c607040e004c00a85ed02ea2e44307893f21421eac2ac401580262c8446981e502ea4d840098b91093a005405a8b1f1a5a252443c83cd076e0fcc108855c802b12740f2817526c210ac0098b910c0e2e0c5bf8b81081e16042aa832b0f2a418c14b885f002a082c065449d86fe1b22195c01302ea07949b08b7f170616045c88b770aaa03343ca8709052e157c0ef832b02f21d5a14bc0390bfe487c5c287530eca111408d83f1024215e421a80e325b907fe5998e211659079600986071642081c2c8849d03ca004c58883cd163e1644303829703fe217c221c6b7026907fe1db844311f24284a6d87610fda07fc3f8444387e60dac3fa86bd160e0dc4586429783ca004c58883cd0bda2c7c1db859102ea2e443038795105626944d590a110f252cca6d83f30da61d8414b84e910bd0a5e1b591790fee2c1ca32829683cb004c5888175172207942b2844283cb004c5888175172207942b2c3cd0bda1e5459c455d961e0dbc583429786e20a5a2accb83170e38845b944438b22110c35886d1297e0752221c4b90bfe07a42ba85ad08960e74221836903aa02dc21a449d835218820f2c0390b2207940ef8575089601dc1b4849d03a915567d0813b07a62dda225c5a326850cb6218848c82eb0cb43038175040d0e9e37c86e904c906261d3803082eb112c0ba81890bfe3c7407485e3037e00042aa85650d15155600081750bc606fc2498558889705d40c485ff1e3a03a42f181bf1d22406c0b983cf03d20e7496584350896110c90f821f2492099437491610d9905d678e80e90aba05d478e818909be03a40098195016a2c8432085548abb062400085e3002606fc2bd858d032a2c8447d85558bfe07a41e28b530e124b421aad13d0d5105d66de8175079e1a8a0cac5c50b822e520c4c607040e06240ca86071e3a0d5407485e3037e1dea0cac6070e2a00042ff83550bc606fc2ae855503291c5630382070002181c78e8355031203a42f181bf0bfe013c38a80ff24e51c562c686a28987518499e848c86ab077c10341899e3a181c103901b02e60fc2009c607040e17fc0c480e9002600e480d83cf1d223c742f1921f0e8207a41ce821f259610d41aa84430896492438a86e9092a130a1aac1891e3a004c07487410c0e081c2ff803920360f3c0f4839d259610d410f83a1243e3a442f181bf0926137c96885bd249245841aa807f042202923a0c0130312406c303820700720fc2265c78521710c7e7488f1d01d206fc10f8323054a44f425285750af216448b441898c0e081c00980390bfe06243a0831f03a6035407184cb00620fc420383c5088e17fc3dd8d970ed608443b28d1505d60b846ab47bb85523e4a24ec179037e01dc1678448863f1d043038207002600e418f849d043a0fc224ec5910c0e12723a4c7db0fd20cba18fc31f03aa168c303820700261d042ff8571099e17fc0ea85a30ae216940f4839d016e0874223843a8def1f143e8832e863f181c1038013007205e41f8831f0b22181c3a08013093b1d94280431f8c0e081c009803902f20fc418f444980024a0218fc607040e17fc3a08013007205e4265831f03d20e7410f844908761d94223857112ea002c1554449816e16b424e84a4863f17949d08255063e16446ec431f8bca3e4c37386f7094a487c19a854502f24e843c287ff007217fc0df84490b5a112c3438435059e1fcc18f80b68e83181c009820703be1b4401c81df0d6207542d2821d0e0f069c19d82cf016d1b460bc832a8d6303543684189a6c2004a0c2c5c50b8631aa009c607040e075c0e38189219a06140098f1d01d2181c10386418342013c1e7438f98860db4618432b834e068419540138312181c10387ab0e0e004c2bd8611127e42846458c31069f388463b41e187e214341a7897c830b34cc3a040138c0e081c0098d33038e075c0c48741219903fe2d1850d01fd004e30382070f56077c0c281e10026082e10980a48027181c10387ab03be0614071801303aa168c0f087070c8206a40e381d7031243342ff8777041652c4006822108a1082e071927f04161ae423282eb11ad082e3fa8213071d004e30382070f56078400087070c8206240df81d110ce082c2b2801318c107860ef818501c607840d081a90bfe06fc21f84e929620c2c89e86a9008607543ab85a30b4e00348c34043a24e010c24646a98d521ac413246418c0e081c3d581df030a038c0d485ff10be48a4274804f03aa1694320874909ba) (ReplayFast.packedGroup 6 0x12340ba8574849f004c001885512c609543bb4233871a53320d5cbd509f230720c4c3d703110226151812c8007004c001800f09d20224258809da43e1d4c10887b30d4e1c7c22281d50d2d022600184e30026217400781ed0c2a0274a1683fb07360e741d081ab0112096405281d51f3a1abc35384510f52142c3af8745287d075686f93b72716093c95791f2835706fc282858d0bbe14d49108499085a444c299408989c602220c4c5411ccd02266cb81890d720854044857b03322cec5e98bc117aa129c5e54089a54202220d1c18905c206666098c09183a129c60d418997b62f945f78bed16c6129a04ec013071a17ec001885d001e07b40df80010312027414683dd0e4e0ebc2b789a70052048c90490d521ee15e20c4c4e30bf606fc2c685df0d221e1c91087d5030f131c3a5412d825a3e5c0988fe0813b000c2718d9700260e3400791f50002217405281ed00d20fd404e87eb0312061c6a8937328dd061e0968186831317ec0df81d305461c3c2b7874b025f131c2de412d825e04b47c5409d813a05067e5825d20610276170802398261604607400b81420aac33986fc8007004c001838926c2487c2fd8023020607b41ce83c5043e002c07485e31d52084437483a7297a129422287ef0fe21aa40cc857b25a203dc308893d213a02742cc85c50b82076c663409d80862f42005c607290e000c00980230206087c9b0839d1b2e06dc0f683970c2a181c00582a90a0205043ca84a503123ce2005c00326c2365c00980230206087c1e2839d03da0e5c30a860704220aac00586fd093250f407b8043196e0b8465f40238bf6004c001838926c2487c0df809d01d2178c78e901b09260fdc0b98323043e44f4132844500020ebc14782cf0046155c18f4023888a17ec3dc802300da01e426f92d108ca1a0c1088f9d16c502763039487002607b400193611b2e0e241cb86150c0e027407180d5043e10c4280843f02821e543db87c50f9a1294229848d093201aca1e81898e12068c27c8fc71839050621f801303da000c9b08d97072e185403991ad1ce214344ba818b06d21c240d581a309f2375460e4073a32601cc2238574813b004c1fb81ed00060e2490f81bf0c0e0844280809d0646087c89e84a50d524b8a04ec43f26c2087c0ea85a3235a121c3db87cd23764be481a406997b213e45dd4027814208ca001c189004e000c00e8607290d0076009948103da4c7c1ee828d037e11c43d987a91e02105405080e3003a4c040a0401d8eee10fc2614003804e004ca408607290e17ec01381bf002600741fd83a1000614142ef86910b7a192c24c84a48007009c009801d07f60e841ce8467037e18541ac80e303a6156c00191ef17d615cc04e92f9014a111c035806912ea122c005943f0fed15cea318f9c80071ea400984670c2a365c00194cf0fed000e3ca80030d7a2f1c7e38c608ab717ec3f887f50b0a196c9ab87930ab614ea1acc01307f60e7423386150c0e0aac00586650dfa1264a1e8d51131a03fc2d2401d80260e3400e85050bbe1a443e585330ca214da00ec01307ea119c0df801d0ae6181c00082a30ade0ebc1ac85a5890e14022b9c2a308e100760098467071a0fd40df857303aa0074879804f01fe121c3bb45858fe21fd42d6875528a515ce00986150c0e168c2d285a70ae61ecc3d48585287a53244c6830b12fa0ebc22391508b0b466ca2287368ae7181c8d685008ae3187c1d34027804e062678e81bf0a92124c2fd85e30002062431544718bf615cc00083ae834711c45ea40278026009c1ee81a31b2e0a34233861517a217bc307893d291216122b7c5b50eba0eba238c0cd187d009e013801307ee068a139c5c50b8635820d1c5df0b1a14140df868d0d221f141ac8533227a19ac252410b8af21f3c2b84069890e1bbc4be4027804e1edc00983f90216181c2fd806917b2068c3f2867b28c607542d1850108e215ba0d1c7b70346263ca4387f30cd21b7a0d1d24d23d63e72034c013004e0fe41fb86070d9a084c10a8001037e181ca4385fb0f6e1fcc36f8793088e01a40d1864e84e3142c3ae913d04c90946252875b2279009e00983f90216119c30a8607004e2f6412882711f3a0294022932d25f2164421f822b00d6121c8cd897484e31f343689460804f17ec00983f907ee06fc303936f004e09c413994872605042e6cb84670026185427c8d970d022f54a88893f1982042c66841a383460b3c1ad46dfa96a1fca368d1bb1ce21402013c21504261b443e687cf094a0a0489e875d0eb60d640138487013d1b463688281290e1fcc2b987930a161b7c8d691568da31f943ec86ab0ae644f43d245738eba15bc2b9844721ed1b3635e85008d031a04307893d213a05ec662446783da004a1afc5ed0587171c2c082c285ab0b541cd82630f5e5314233835e8d171e14345819c8d9317f49df46bf876e01da358c18908091a8e197868b844e4532326c3351515190629a8450889b178422646218b1a00522b2c58d0a0a17743c1852b229242e4845455d8b1a51642c687b30d7d15666bc8da50b9a32ba2aac85112c509e64228278885720f413c440b8c7e18d43d987930fd9101e32693f886cf1bc479243558de25314123877508a2102c353874a852f0a5c5cb432b964a17345b9429796562dd44ad8b9a83530fc406541898386))) (q (ReplayFast.packedGroup 6 0xc7c052807f024e096420e87d528dd049e1ef83fb071a049c35787e10c821d143ea91890746093a093c5350b1a0884093874a83074284191409d8306004c19d832d036e02720c1c60703060804001832d002610040ca82cf166e0cec5908b0b03120f5c15a8d8707f62d4c30687950e1224fc85081ff27a6335c0c580f70a82541495a418980260e3419d9481000606541678b3716422c2c1eb82b50c1a24fc85081ff19ae03dc8fa8188856b0cb400184e90169060e00981ed03060cec009832d29020f7c1fd838d03da0b3c00184e903aa0d5405a80151e360a5c8038b0b056a0ae45a941ff83fe2cd219dc01310ba0cb218fc5fb0a6a0c7a196c00316390c8e9b88a4e863f3e341d4431d900a5052184cb8f1f122e42167c615002509ae3d9869684bb09ac12e9032804f3c740748026857b0a34980932c85471ffc9e585e50cce0cd2128c001063a0fea0f0c3db0c3d06a68f3812c819717ec26b86b0814f092406580a7075d031e0308249018d068e2e18b6881970c1c12584028113092403040758ffe17749104073a60e0684008849b0e0d01a65df8db51839000e0098607000601a4039828d263e52049fd820080e701a400180130c0e4d64039859100d201d44b187e3048e1dda03ac0130c0e01a4001935900e61644009838d071216342bd8615034501ce00980690352000c303820100d201cc1aa8013011252041c691ef00060e244b18f890c2a181c280843f1ce249040ef943d0e12540c03a82e103c2357c6b5869f193501d686d818900e902263d480ca80e701a400981a900e613a4009838d071201cc04486af0d4e1f543f084510efa0e8c3a2824fa8c60aaa044c013071a0294034948123de0e2403980030c0e022429a822128de1d2c100807f024d0886371824e824f07042fd84cd000252c43208221024d093e20e842d0fd90226009838d014a01a403980030c0e08042fd83890c0e138c2f3808903be1eb4a37408987be07041c4840b0bf607a4044874b083a0d4c401853a811352041ef81c10bf60e2426380010b7a02242b7407380d2004c03981a98c0e000c9ac40738006181c1008069002652041c691ef0352137c0018072835301a400983df071a181c28080a500fe093c2fd84d3099e077c31494b10f72219413282210351093e2fd81e9034206a4073812c801b168c2d0800c83cb48ac8dd832c81971ecc3e583351035027e6398c87185a256c5da40698006004c3038069013e3a24065810ba96e5132065c3dd051a1644065930103c9032e2c887e91d121f9442e8281042608fc69981a10352140204fc00300d23a24127801307be17fc03487e50fd21f3c2c8858d0af6215442e80030c2a181c06582cb013e029412883f10a1a042a128c5ff059e1b4c12885ff0c2224fc45590a1061215e428583a70d2e4c5c65482a3057a3642184c445074e487c0d142cf81ce45a4085c4cf0215027e03487e90c0e000c06582cb0242093c2ff87e50fb61f3c2c8821307e2027c28683090502042c10a84db0d2a1d6215ecca90546368c2ac8d7506be32b2151cd23102209c61de8c9c8197093c249801307be17fc0e080690b2200043f287e910ba07a42ab855f0342069c96980cb04260294128c2bd1f3a2faa127c0690b220a8a034c0030c0e01a4100406ba6e642ea034c06b024a004c03583dd0bfe00ec14681c1072e15bc03491ad0002530a0f0cd71019a35da035c06900d6004c00184df10aa2174039c61500e60b846af8c9b1ad61a4c6b440978d26321a03ac0cd19b901ae03480030c0e01ac16580750f6e39c203ac6070026215403a80950596029c10a8211090e1ee41fb827080eb0e3416586bd04220a0403a8215049e1edc1ed852d0c9e09643c9406b802601a4303800300d6026404a80970d7a0e340008211042a029c10085ff07be07a40d08251059e4e043f9412787be4c1c0d0830b0979025e01d820080d71af41c682810bf610fc26f848d26de14149a992a7235901a6009806900d6000400186072a020a3403088d9040207841ad93fa80d3025c035801310aa000c30380a50546133c2fd94b1024e0b2c43287b90aea042c9a983a70f9a4a148b48f9d01ce0fc403442cb83be0802093c3f90025025e035801310ba185415185fb0596025c9688687024d0b2e0098003054601ac1fc80a50002004c30388d904020784165803b034e06848f780cb1f3a039c3c74097a336105a034c61700d101ce6498d031a2a1a4c689406b8026000c303806b2a020a3459889a707ba0e5c00088d9040215bc2ff94c30b5501ae039806b00e6004c0018607012e078610083f72681025e03681e480e70a8c00980030c0e025c0f087cd0d661aac18f8265074e0a4431482130556136c06c8073067615d218fc50b0402077c8d541e1871a0a0403a820103be078412787b7089505d60e19108812f0a8c00980030c0e025c3e681750bf608041fb81e90972084c1e7417581ce05d204bc2a30026000c3038213012e05d606c820107ee004204bc001012e080416581748547181c009885d0a01096610081df28b1093e86f918f0ae901ae03581e483c3077c0e08001042607820f2c213013d05d61ef85ff03d200ec1c6885504220a0410a90df254e1b7a001c013000621547c489631c12179402693cb03ca1dd423186e7049e164435490c50882) (q (ReplayFast.packedGroup 6 0x4c184813909e2000c308893f1156170c08e81ed06662efc60e87b30c2224f44d083d927a6010c9d9818b01ee1c240a8432d8eea099217ac5fb067637dc222850b064d05060a0923b206104e606d80131f1206ac09c426998c2160463b41ab8c0e3ef209cc0db0c0e1404009830910aa07c43088f8903ee04e460e85fb127e22ac49e909d17aa31dc5dc85ef07aa37b42e681d9180e30c40c5921f274219342d184450f6615e209cc1f710aa07c4308893f115624f47c48bb518e62f446f685cd0676300c6168445243e1932085c7ff05ea126c2ee81bf063a11142238269021503fe64f8ded1a4d036e2748591087e17eca58801310aa3e2418487ff027213ac00181ab01fe06fc06d41ab8b8606ac590413980260c240f681f10006322407fc5ed0b86183c49f88ab176a0cb49ec8c0281b709842f293cb1c1200cc06d86710ce616f46a8813901fd0cee4d0909d0bf63394a148db50b6614e219bc4f917a10cc616e8c02865b2c9c6f68b58864707c45e8431f85ba301a176c2ed165603145ae43098c2a004a0c3c5eb030d0bd60df94aa85df20f4305402b8c7a00aa16ac60107fd0b3e2be845e856b0f6c8be412390a6048a127d1c10d3505be001816e848b2114198422b851a2cc20e9c3e305dd07361f18350835b0f0c23d4197876a160a0c3c5c1090105f61e584d8829f0f1c2d741238b2606b206dc33305e9030e2e283b704f901ce9d48bf6802701cc29f80db0026030c0918273183630745df83cd0bda544ca74860f127a24fc4a4909d214221e40ec805f002d048e06180130246053c1e585ef1822170c307893d1292427443c81d9031605f460483b10ee6502c605836b06e249345ec8245066630620bed1d31831053e03992fe8247004c0398bbe8187004c60640bba14e1d3c52b8d23018602ec36a86d90b11042e17d817c81fb104c20885888027036c039810b0026171c2e185c1030a2eb41ca8c62802714fc00985ef01fa183c49e8123032e322a091c0130bde183c16d893d0246053c0cb8c06829f181c12a8202824732242f7860f032e24f2009cbd105b6004c5de410b80e6311c5e285c309f2313c2788b1081b7042c0e980db02460f2c2f782730c1e24f484e81d90316252443c893f2142306c1db880f0d821d841b58c190f5e14a44228331229611cc3f781870e2e1abc90f82648247036c0e9810b0a7e048c0c280fd18d5048e06d810b03a6170c29f824f01fb0f2c2f7860f127a42740ec894910f224fc85094e901fa06ec3fd83b7101e1b0415888f30ea20c440a7401389e2004a06dc0db0246304206dc1d30bde170c307894910f224fc455810b00e6181c09181cd107e036c8a5811d18161dcc8e98c08839b3064091c0730c0e073408582db0246300a0e9c07327862f420e6c723086620fc2fe81cd08e5042e60681d31aaa01cc0ff8003165e17bc27c810b1701074e2fe80730c0e313c391883f086646a40e6c5170c4a080a091c83d05a9036e34c820280ff2d345b281cd16dd01ce06d807300fd036e03980030456027e171933680e701cc2788c1880e701cc151822a80e701cc09181d30456045401d809f09e20edc3fd83c90c0e217c6448c3f0bda544c5a0860f05660aec49e89491c9a21e4475833707e5027e2788c8680e704541f680db00e607ac09193c30f5e1764394872f013e14142c6842d235a444c1ab409f843a027a127d3c3190d08b629893a90dba1674847422b83fe08b2110c2dd17ed048e110842b0456093c0018122849f04540f5803b183a17b45d18c111816171c1da860f127e25244558879023a513c3b9836f181208445ec407f80fe2c2a11dc05d18c108861108003045601fc99b4221885608ac0f5824f176a088411d424f849e0a8e278825985b6300a127c3b50b8e06e408a803b0792181c1108c3f19121ff42f695131f6e183c15984eb127a23ac2b28fbd066e09f211dc2db174108ae115842b188e314c5fb85c30bda183c49f88ab1bda2ea40f5822d80fe2c42115c1ff00250886428835483ff13c462741d383d632920e6c5ed0a61061e60d8c131812144460541239dbe2c2a08ecbf11bda2e8a085cb870a622d4206dc3ed01b6034409b801081970efc0dc82f9039901fe065800300fd032e0018ede813b487c3c4826480ff2fdc030c2dd18190156116804f0096151200ed33f0501000e303801300fe0cec00183dd07f60a3498f802702160802001c07f003a004c3038003245208042008b910676004c03f828d07ba181c91482010802000c3648b370962024c0c38b20803b004c19d9481002601fc19d860700c204941008123023a17ec46c83dd07f60a341c4931f0ade032c00e80291e02482486a86350c7a15e437e90f70bd100760098003061201fc1ee833b07f60e24303820121c22cdc46c828d0e661cb415184271642007404e805481970f7414690bb0002038c0e980cb27fe08aa030c33b00fe17ec009860711b20f741fd828d134e018439983dd07124c7c2b7937d21aa08ea053c28d014d06266ee8cf4830f183c04ec93d127e522485081fe80ff0cb419d8607013a049c03f8200824f13a429a85fb0b1a14140df85df1b7a138c18e842d0a6614dc000925b085e19740c3852680ff004c19d83df07f60e2419684e900260cb40078013065a0cec04e860707be0fec0f6858d071a) (ReplayFast.packedGroup 6 0xbc40a787a280eb185400b8bd50bda01dc0018b05177a01d400b8bd080eb4f645ce81bf0182170c2988bd310ae4f2c30786d3127e247c25584a9091e01d45e5840f09d22f1a03bc01717aa002c03b82c3002e2ef400b85ed010e0292161cbd50bda170c0fb8b9d1f120e5c5e58bc10726183a052c1f7173901de005801717aa17b45e985c30c1e14c449f8bbd03ee42f45ce401780ee181c1038615002d01de00b80770016029422e82a18b8617bc307893f214203fa052c0a5002d06362988bec814b4e5400540778016134400bc607031a081c0528c89014a1a940c6800b002e01da137c36b27562fd2046c08d174101de49e909d1a8203dc6018c4f07660b9403b8beb09e630fa11dc077187d05466018ded1769005e05286a5127a26846da879527661c2484e8d4101ee0634005910121ce0b441cd801704760a344d08db50f2a4ecc384909d1a8203dca14818b0676054486a83351e720854132423b8a162a3a00bc6a5127a42746a080f7001626849d9870905a244046da87952852017c29f860710be005c19183270c860cec1bc84eb21aa44dc108826f291d06360528c890d4a24f44d0800b07ba52241d1909d0aee24fc850818d054251fc161418d87ba522414680fe814b02949ea40bb8c0e023c1014017927a4274a14893f214222ac33b85c3002e2ea44fc8c511866063405d4017929221e449f90a1127a005c6208bb701af0ed403b40a58bde170c005860707ba13c4258885d290251f41af8507040250b42f293cb0666013439d86eb0d4e1ecc06b860f014a24f417a844504750d7e00185ef06be000c2f785c300160dec3078531127a30bc62083b925810dee6028bf317ea19fc1de92c112790d7e6458531180d0d6e1738bec86b3170c3078531127e53dc5db4357870e50b21aac721280d0d461308200864f037485d86fd06470a3406e80a0863f4e942a241d383a650d2047c3330e42092c047409b870a08f404d947080e30c7c3ff83e3037e037485780710a890c7e1f181bf051a11fc2f48dbd021a044439f43098002029a17ec44919850bde06e877085db0dfc9a3416d86fe05b20f2c3e303c90b5ea7588b68587435419d4145828a1dc215cc11708fd0a861c1906884e317f42e9426b86f60712119c3dd03cb0a349e241d58b02128a0d5d0d1192d042e1e086dd1bda031445788d10541035e22081e50ae902365f98bfd05862fe202bc785243e02341c480db064e1ae43d987ee80271adc06b400b8016304402b800b002606ac2df85c70b82061458a8bad18c60bf40f6850518da2f2408581d50af61db202ac055194908b665285072a05075677c8059a13a01620d5c00b18d2002c02b800317f62c54009910b18da06645d684f903da2f220ccc5ed27b101fe7c48c6280af13c40058c6880ab3e24a81400b80aa015c03f800b0182306c09cc5c30459002e03f805700160154009813916d901fe02b800b00062fc202bc01300aa002c02b807f05ba05060018c0280ff01fc58f8139808e14c42f78b0503da2c0a03fc0031611015e005800300aa170c009819900fe185409c8d6d0282015c68f413980aa002c00181990cfe24fc850813880ff442c03f8b6c8333002c0018055002618540cc81ab063e170c02a800b002618540cc81ab09f2000c33f893f115607540f6823083ab075416e8ba083ab53e443041ab9642000c2e185ed07ae183c7db893f0f2a22ac27480b50d222c246f685311651066600986150016000c02a8611127e22ac0cc81ab046607b40ea423383da0b740018ba10d2630120d5c61503550666009910b0016000c2e1819909f208c616e8bbc83ab0b744cb41ab80063f220ccc00b000601547e441419ada4ea468f413998364ea45f8407d887e0cea005c4eb002601540058c1900fa07c45df407d8c2a30742e185ef0c1e24fc49e909d07b23edca148795031601f42bd80230896306c0d6813880fb21742f7860f127a520484e8d412852017c1ec8e670e123edc3ca893f214218541f78c1b090a01f42c681990712040c1cd8d63027307dc5d1407d825247bc0a381408017004c30a800b09e20c8c2e18c890bde183c49e857b08d606aa005c00b09e20c8c009400b89e2002c009861500aa01f41c481f70c2224fc8508bb501fe060c643407d83ee32242e183d5008653ec0dd8d8702720d0461f400b802607c40078bd100260f6c3db83830b8653ec0c5836305ee493401683d5008603dc30881bb00aa003c49f88ab0c2a07dc09c800b0a9e1562005c363060a0e8c308893f21424ea469e85fb00fa0514005407d931e01f416b810f042600c209cc611127a1ff45a982c111d6321c1e1827082632f4c9d48bbc81ff300c9d48c8681b7215c3c28a8b2382040c1c4839b26b9015618480db00263e2402a826900460f5c2bd813910ae170c7db8e670f2a1c2407f8333046604c207fc0130272015406d8f89004603fc05a92fb07be51f41708b6281ff13c409c4055802604e4278800301fe098471686eb00a904c6353844504d652840ea40ff86a2004c184813909e2000c308893f1156215c078813105da3fac74483df28fa000c176860729024d6407f81d521b608c47f1413181b6004c09c84f106a2170c97d83df28fa029400180f110ae0f5c5a9860729024d6408181d50cfa0ae48188fe31f46401c098862086a3))))) (q (q (q (ReplayFast.packedGroup 6 0x50a46a0818b01ee0b942a88be8816702cc6154123858209ea059cdc509e22c6a035d235000900ce626800509e2483458d4021851a0dec0f0824b04920da419a90ba800b32040b18123006600140fd8c69176a30641338c89275a1b4c42c81f503fa2f4458e8ef9017e22dc455891f0b6e30b42cd8c7322da0852002c005275a198442c85d70ffe07f41ee828d285a06242f4866703f60c8419a8415005202cc120830b0042522c0354033980600cc60c82dd03fa2c72019d3ad0066001433087010d8e1b2c42c931f07ba5284780412382c60814627812308da096460c41239806313c6348c8903f22ed40a888a90456427409182e91639048e0f98bd1285235040c580f705ca2fac0918551187d048e0de8c2d1d2a0db417c8c7b062e048c63941f998060ba40fc8b1c84570b6c60c421589ce3172102c2051832313c17184ef163908162778205189e2fac1758b1c840b13bc0b1818918d2313c0de938d0f0630b43b08c7326de08ac5da85d710a6118c3558241271a1e0c63990d9293e0854273841518ba081420782a9003a1cec1c6422b88ae30fc1bd822b042610121c6c3870a8a52f434286ab24a60d121c3c7330d2a133c168437b851a0f8c3b7434599d2022c28a416382c632020f7c1f71765058e63481ef02c60d146434379980e011c5dc433b8676030405f8ba0868b300c02381fb17690cee58180c51611058e63481fd190e07ec58e8bb525ca22a484e816303ea2f420b1cb1d02c63224a2b8ef91831058e58e8163109e438460c90050f5e31ea0f7cc8103de313c2778b1d09821e9a0f7cc890676313c6408379187e07e458e834503de2f421a2cc87189e0ba460183b722720d14175858f17d6084461687731c4223dc2358c7286f307e458e82e9180607bc5e882e31832426c1b1c2eb17d50cee644833b18d2313c6438c81176a0f340238c0309de2c748c582e309aa22a460c82eb06d62fac9d5822b024a2f4219dcc6919120cec1b1420b8422082a1b1cc4f163a2ed461f83cd05d213546018fcf06da0844616433b867607cc640433b98d22f4419d8c89187e313c58e8bb5017e00f21b0cc7d06b30d64645435f97a20d4c64443598be631021a9cc3f068b17cc63d433b89de3202191c5c529650c7e0fb84c4802f211400b42a5a84e1b2c15290fc84e31ff41eb8d8711e61e5c3cd827085f70a4c01840db81b60d4217ac37f0851005e17f83e70f6243d46c2837f0e9a1c5c38e84ad0b2e005a178c1f7003d0b0e3c28a8b06fe0bfc37586e126ba0cf431940db9f121e141c480db0d721fdc27f8596843f0904a0e40a787ca070414680a683c707041f2837f05fe4e44113913d043e112419e81e2854f188c2a24279a9c63b4a13ac3ed02b21c4a112c8450e4a1bec87a91468057210c9e585e508b219840158332843b20041f5828d044a4e1c086863b043a10e203bc2ff07ca07042f4828f227a01da138c8690b9108b6428859a83c7162c73d41a98172128418f416d9d361b2c87e414f85fe0df410b84251ab504861c2823d0caa195c598847528d9029e053861f0dda0d4c1a1925e81ab0dfc1f29365043a06940cf842507e20a9a053c28d07ca06fc85d800101aa029c1d782cd023e115208dcdbd0bbe078c0ef812102360fc417d937482831e1439c4139927a24fc4d090a10be22d3c9d48b7c8167269c0148dc104960cd203bc37f0f0a087c113833d084a4d9200bc7f506c60d8435c86a71f19002e00b800b188e02cc27880768167000c58a82e917f5029662a809b17c502661b983ad02d9023601882930891002e0058077802e31a203ac8552741002e00583dd002e01dc0fb800328fa2c5403a8bfa80ef217400584b104e2005c1168c6d175a30943fe85ed03720eec307893f115642840e585cd1b1202e4631850718d6348c85394810da60c4c61b90bb07a64d7c5fd407585ce2f8a01dcbfb162a4f645d640178076005c005860700ea09e403b4075802e02640f6808d007601d458e82e9189d026603a8c89011a00ec03a8b1d0bda4f645da408d80ea00ec0a040758016005ca5b8125007601d4046809903da0ba4060813918a20b9c199835517bd02660058017007601d4a5b808d018204e409280030c0e03c4104941d0132215ca8d8358813304b40d4827526b102362e18b210bda183c298893f129222ac43c8ded160607b404c8b1080eb1c9ca5b812500062c245fa8c070bda19fc4a48879011a07b45fb877305d62fcc03a8bd6811b024c27480030c0e0824258808c81330ecc1748049163e2c3c1b691d3161900ee00b800b07d2044c9a081a7031607ac0f8803b0b8613c404c93c10b86029430785ed1911029649f88ab02a102669ca90e701321c2462980cd1865026614690e725160b343848211045e544c6188345188501de2ff8d330a4615a439a8125287a06840d3856d0ac2159c2808499093600c4257807701664f1a03bc42101321ad4246407587d24f8c10b8010802f005c03a8bc500ee000c58282e9177901de03b93c1001501de00b800b00ea2f4403b8bd50bda2f142e1860f127e25244558879049e2ef41d98ded00922e748e9808f234101de5ea85ed17a601dc2988bbc80ef2f1429f8299076e17b409489d90b860ab45a095130c1e19dc49f8949214221e440788110e9e1b4c36c86d50ba2097c46a8983173a) (ReplayFast.packedGroup 6 0x171c0f18077012e01fc58c8b1104362c5c2be8d870f3e003c587407f8bda002c03f816f27b22ffa03fc5ed27b201dc1eb85c70c0e08ac2be807f017e19fc7338fb712861e7c44b808080ff01fc623422b80ee0f5c2f685c70c0e2d4c6c3860d0f3e250c44b822b017e020625a80810b7647041618bf48457311c0078c36812f01dc04b82151621025e1158693042a311a03bc3d70bda002c2e38b1d18f6025c9ec8fb718061e7c03b8c3e812f31a404b8b1c83c7002c5908c7f0bd64f64603821103330b845f7411d8056138c11e8c89023a06640f184cb1805078e2f685c7098a09446c3860d0f3e24fc64382f5187d066608e81990f2242e47c48d288333144c1eb85ed0ffa171c0dc84c503322d4c6c3860d0e161c343cb879f127e42840f183c3019e203c03d862683c734ec6c0878b03c50666262857f09be317208ec5ed033204742f082490c0e01d4064411d898a024c08e82518afa31ca0ccc5ed0332166c12893dd10aa2e12128c4df27b204220ccc5ed098a066408e93dd173106660cc84df021108f60e085491912000c60185ed047a09269ee8b1c847b066411bc4df016908ae628821587be12fa0a6c57d18ed04761eb87fd050a0efc2e381b919422d4c6c380cf127a24fc4a4870b0f3e1b6c47588ab00f609c40a681c8812713142f5950727ba2c7a015c093005613c46164093845600ac10a809303d62e8a049c00b1822024c60e91ed1831024e60c8c150b8e071c11b8235194204ec49f8093115604748e082f5183508de3c58237045a306a11bc5eb008e037c5f889a103c617c46054235982615f460a42339bda2ffa117c19f25ad08ae01584f10546089616f821117d505de3c5850902ee1d2493d421589ca00aa107cfcf187d0836271800a84171e7c7db42058bd613120fdc5f11342037a0fac78b27ed00ae01581f503f608145858b0d2382027a102c6f307de07f630391d3041107ee58f82e3183507e62f093a0805700ac0fa944903f230245858c1d0a9a24fc85094db0ec2078c76f41f985c62c340fd893f2142536c3b081f883f7181c403849d08120b3c58b878b03f3078c04f402b805607d63d38b1c805700ac60582e3161d00ae8f685c500562c2c60e85ed0c1e24f44d085f102de3b7a015c1f506de07cc04f816f0be226ac43c82e300562c1a0fac3b70b8a513c47e88f52a2207ce1718b2083df2c340f0c2e917e50776864906883a726944d0833e822f090408b841505a104de41e87ff07da181459182ef0dce0a44a618137055506f64d288b70ba9020e041826483130dfc3c282ff067a074a0b4c63d0e621d1a0b3c6f50899055e1d183030a39051642882c2826720549ae410f907a043a07dc83d01f5049e41e8156821f0fac39e85a1277220dc39582ee821722d474a4101851e043a07dd4c5130a0b5438c839b01f64504196881a81f7168c3738335102e0bbc3af40cb841a083c47540b3877a0f0c5d240ad84b2313a04cc3850d11024e605879f182902165d3879f1761020e1f1823d070a0cf4a4a406b973e0dc45d24033878611ba015c3b70416513a004cbed06de3102002c00909da0012004c005005600cc9148005001200ac019803704662c6c6e28c2b07ba2f3ca2d8c8510ba520498f942d187a0dac15e82f902d231e45f48c2b19060a346338727012613a47808c7118b6444c31f86350ed2103c04287931f7100de14683dd0ffe100442b82350de21dc40a28247285a16a46e08251291650fc1a68132806700240028c17006607c458d885d03da0404954403398ce00cc64185cf0ff6305c0048005005628445e781bb07aa01ac58d8dc501f630ac1de910b190a17d477c88b7117222f445588df2142238c4d492e517662174a408c3d05f2226414182870512026409384e918e2316c3b488130da61b6415580b90aa60c6c1598083006e059c417861d0f3a1e642e54099987a2f3c1ea8c791eda1e7c0ee82bf069501ae27880048067305c00480050056100442b82371766091c638876100660f7c0f883fb16360dac6e28c2b218e0be461e8381255100ce20084f1040100ae0028009005630041ee84f1163651f4a07402b9802305c0158bcf001207c4019402b9802305c142800918ce00140dd83d510ba00ac61583891b8a2c6c0fb81b7263a2ecc61e8c851bda0efc3fe85f5115242744d088eb285235041a082bb105d00ae142802b00d6320a019c2dd163500ae1dc83d5050a3e240198c71187a0be40158c850ffa096c06581ef163500ae7c48c710c2a00ac63c9201176501ae0858bb305ba5352019c85707020b645f4400998ce00146268033013230f4035824f044a320c642800924522f3a004c3b70b9e0a6450891392966479436986d5001230ac6e290bb163602e406e803d176500261db82ad06da1dcc2c388f7045e427413d83471a8202b43ce828b001101ae04c8c3d189a319c0028c0100d602cc0c48c83275242a43b9418983120ba458d418985f20db40f58bb3062e141c638416387662d2a04cc033189a001404c922902422fa41728c008133001401993a7190a0f8c6268bcf02c6093c1468c8301320edc615909b29122fa447b83712815058e5e7800500664e9c6428c4d18ce30040b181891905058e9d48163132506266008c4d179e00cc6338005040e4e9c642808f176637b44548163a13a)) (q (ReplayFast.packedGroup 6 0x184449f8057024a14fc1f480591a65015e02b8b031ac62c7a02bcbb511564f7c6b18c04806b184402b893e801b003400ec38b045100363c28453045208fc04a9470800f0c34011812509be00343e7830d0046106c0088607041201d41c4816f07d24d040d381a1000e0c3401183e9043200d4252400d861a008c0928607061a008c20d8011041201d41c4921f02de0fa49a081a7034201b4003800d0fe61aac3598266801b01d41c487d9005a00741208d090139001e945826104c60a54016804b013a001c9e78387001901b620d830d00460fa49a081a1034e181c008820907121f6c3f2826300da090420d830d00460fa490f821904cf099401ac0351a11098e945826104b30e8c1134217864a041a0cfc19f042d053e0a782ff273e0962130c2fb251506461f48059229a064209ccb1502722c8212dc21906ed096621a940c848f2e7c5f18ded17ad085e1be946c834b3f047f5419f966206940cf8293042e00c2122c4e50411015e02b82451769015e4558f1b00ae2c9a122c93f115624f44d085c7017a295c69285f11a7d08962f88b0e842b0a9435141c58ad243e49e341b787460bfc13a419187d207048ba8315065d056612086ad0501040e0e283e903da0186322943300b30e8c0ac405794ae2d5c5ad4055881a3b5a01cc11f02320fa40e08281058e085c21c402d806a1bfa008c3e90072406c1c8941b0021008e02c802d0bd6005c01586070712008c02a885d00ae01840db81f7020608ac1cd8191059e183407b857b0afe1e2c3fb86b703b22f1a0c8c93d127e42741128e9506b2358c5d340618c0e0184100417b8c7218d43e14061842a003c07b82cf127a42744d0817b178617c45ea40558056005c01680590046064402a806103ee091200dc01b0a7909165e88c87191200645da42398afa318a030c5eb03ee08ac5e880610afe076427b8183046f037c84e82359d2a30fa0eccc610be630d202ac07504c221547c48055290203dc2be806117a1064601183890bd6181c1a88bd103220f6c17f8235127a0b3c63981650456183a0c8cbd10bd605ec1ac909d0b8a43fa00dc93d127e427483488ab03b23ac45108bb9191606440c7801a846b42748349005164108ae2e285c7176d08965e98d63173903de07b8bca80c30f54030417b9d2a05ec587421590ba0e249e4839b07f5014e0c9805280b300ac9ea8058837b30cc2f98c5280b3005c02c8225189d06ae5e28e951865060e61b85f318d905262e0857d00c103de61c85f318ed01869e98193187d01660568016805b00b4015801700c201640a4910b01ee05bc0fb8bcd071231f45d88c7f030606f20a4c02b00c200b402c80f7029206ac0cacc65032a2ffa0d5c4fb098905260168149176106560238c7c8293018402c802d00560c7c07bc60710ae015a02ccc7b005b03dc1158061002e00ac10681ab0c0e23640058549005a01640a484f880b308dc005402d8c0e236400581ab0a9200b402c8194805b185430382010356002c2f188d900060f542f78b3b19ae18349e9893d031600045cc802d16122c8414283c104f630fa0d5c075001501662f78059137103de015820d17a1018607b806109e2147a07bc00b01ee139428f40f781ee002a0a4c5c50b82368a07bc02b01b71394469406180c208ac63d40c588d622a200cc2f5003101061e583b70bde06ec2e287fb0afa0b3c06193d3127a24fc1728193031e42841ba94db0646239c3b1829b0081025e2f785c5019e183449e893f04f622ac14e8a5680d317142f7853107b206ec3fd857d0a06033c7d08cd726321b6c36b87970f3603e42cf403d818a00f200bc0171811015e02b80da802f005c0158c19177e442c60e885d00d230542f981b7181501a68858c1d10ba002c02b8c1b09f617bc4f3800309662fc2011c3e103c5005e0158607040600ac5df8c0d1832474c60d8069002e30742718096802f30348e98c1b00d22efc30380171816008c9b08ed30162081c60a8c1101ba3a5416b8bf0804721142bd823500461ebc12282630d6e1c5c04e87ec80d317145df85ef0796279c303856b0186407449e893f213a2684850832329b61d8432980f7183a01a45a9874f0cee1b0c2e8846881ef0dac422801718163a541b78c1517b21ebc31940978016305411a85f302ca302a00bc8452296005a016c0f707b60bfc15a802d0292025c3de856327da466c36782c480c3234c015c02b00c2306203ac5e100e900ae030802b042a3022015c06100563032030c1ab03e201840158c208357018401581ab1842442c61641ab80c206ac616406d850201b400e41ab8056018461083df10ba06ac1fd8259298a091c3ba87e1047106ae0158061184209647c48f8f001607b4a818c29161a2fcc5d28c270bd602f42be81aa84b301840158c2103da138c6128c2f161a30c43498ba4849324fc167423d887a5032115c4e50015086e26f8c5e81ab295c69180b90cc5018603080d507da078e1c4884907f505460a88c68823b2ed49ee8c0281ab01840158077a3da313a030c02b00ee01840f881eb1751018603b802b023a01845d491d3189d018608e8ba918a6313c1eb8c510b8a2c4410684c500c22fdc7db87950f3e0354619411d83da0f7c25f8bb4817f15f45d740978b723c1203bc077005607c40ff40818be230ca03fc1f118a501de015811d0016) (q (ReplayFast.packedGroup 6 0x7040038011851a0dcc10893fa800f0c3401180090226001c00583e90382181c0088067059a1a3c0f58d330c061cb403c802d0716067c32281b30322056c10c85e7082a200c097402d9a660fa416693fb26fa0bfc20c80cc80230c3401180090226001c00583e903820e8c1d581eb1a6600b41c5819f0d1619148a68219065e00443bc8116805b00240f8830d004634cc0f583a30226001c0058607038a00b4066837f0c8a020431a817b26fa4dbc91393af006a217c17987ec806b0c3401186791a6607ac1b58113038a540c0f88a8b0fd2051c38484eb099a069c036402d861a008c00481131a6607140f881eb0526001c00583e90c0e1d843c2802d10be0184322836b0fc603cc04a81a480130c340118035001243ba01ccc6d0a62322a004c30d0046002401a812109620e2c003800b07d2070430383ab05261c9c699821f1e12082432291d308a61e24008403580120844303830d0046001c00580090716049401c8d3307d2015487882d3059a2cc411f8a6900b206cc0a98219033a105426288030bd600d402240558c0e0c340118007001600241c58125007234cc1d18293084a0154197827702a600c4280823f28e10156003800b0f0a08141868023052a001c3b087890f0a1de420c818506ee183c49e893f13424284049805502d1024e003800b098a061402b810316c207b40494035800e0024005830d004607041ab81ed10aa0ad420d803b04a20cec01a4045886e0822004c30d00460fa4004804524050026003830d004602742588b8b0c0e00241bf810709fa0822083c00b061a008c258851f020e047c0c2810501dd047e1868023096207f2004c30d004604940044107960e2f5c1748bde820b17ac307893d13420b9400e41038016147c2f581850c1e24fc8508b61163e0ba462840ef97ae2c241758bf68013001c005830d00460274258851f001203bc877800700160c3401184b10a3e17ac5c58607051a0a4c10491cf029e0614307893d1342015c00e82e501e306345f140ef80160c3401184b10a3e00245c583e90382181c12c804b01de0b4c1b987090e86051409681851622544c59040098bd60c3401184b117160fa43b087890f0a1de40c283430c1e0b4c49e893f12920a3414a89a1214221e420c8057003a536c1d98c8b0012012204ec007001603c41bf830d004602749388d32813b0c340118125013903be1f4864503d21684104817929490276003800b01e20e2428f837f06d60c3401186071a6607149fd82090c8a29a414680ef0206041c04e8105001a0322083c57b0fd218440968e090271040e1c4851f06fe0dac3f18251013903c61868023024a001c005830d0046181c08381c11a66047c081837305fe1094287942f01e1040e69981c507d24fec02c8103051a0604104935d047a0cbc0e88f931105047e3c48779082a34ac1144107800e002c186802300730fa40e08d330c8a0dcc17f8227005b1e140168d090831001e271800680231de410b4007861a008c00390e1061a008c30383e9000e004408384e50071041e17f83e9038214648ba841880730dfc09e4011861a008c083901b00720e2c08f922700720e2c083830d0046004408fc28d004d00460038039061a008c08380110652406c1c58607045205ec3f684df0b2d046612e92e0820f181c01c83890489025630380c92a0e09445d8862d032d00e60ab821102ae001c0fc830d0046181c0e780110bc6406c01c80950d7a1aac359859724921fc43e183030cde5344197409582ae0c3401181cf203600e425b83912836114c11f80070022181c3fb8597012a0a0201cc30d0046055c0e780110bc60fa40e087890ef200e4355800104ca041c24a8603074900e63bc8789000e07e4186802302ae073c00881eb003e094480d85e307d207040ac8119023e079c0ef8391086a10f40af843b000245d41d785b3020e00e437f82c9058e243c22782410fea120c840908520ea421c203903084831f2423b869682b31de418680230022001c0ac87f50f8646dca0341598c0e0c3401180110b2e0fa400381f90ef21e240e08001064a041c2448158839f0c34011800702ae0d5c3038244834f333ca89826882af0c3401183e90382055c0d3828d08923c720d3c15720360c340118011000e0fa40e781a7047a1fbc0c093fa847b05ec7ab83a3060646dc16941cf8232047c21a823c834f1e241144181874606020abc4e502ad060632f8f5682af0c3401183e9000e181c09ec3fb0411024e0498bb680ab1e243bc87c500a903361139432800f139400340818c8a08a2036cce91756311409e8c60800f0c340118607000e01b49aa81810412077c80d871080db01b40f685190f0a217a036c37f05fe07041f4820922ea10640a582272861015e5fa85f1180d00760408c52800f0c34011941f000d0036175839e800f0c3401183e90c0e001c29f800d0b2e015c0f685e32036217c3c28f9309961bd400e941b02ae0684114838b08a612dc0ce8f09039e1c24066806d08c903365908b17161e170406641a18afa15fc62b409d88ca2c445908b09162e2c3c1d9833880db49e4699400d861a008c303805703da178c80d885f0f0a3e4c26586f5001a007608c811f003a114a006c60703da217c2f18f930dea132c80d830d0046506c0064057800e0c34011860704120e5c1c4807504a2) (ReplayFast.packedGroup 6 0x2d145e68c65189630ec63f8bb101ae37ba030c00d061a0e5c011403d801a001c18680230c0e0e5c103403597aa19d45e1401b8fde09340aa400d801a0c340118ecb003500960398c46803700f40068075045a00940b2801b18da0de4645401b801a01d401e822d004a059401a800700c20dfc17f830d00460f8c0c2800b168a144c1ec801a80c32f245e98bbd008e2e72012c00d007a08b41868023096201d40058007004a15ec030857f00ce0d84041808103b2022c6038c4302164ea2045c4430019019e02c8bd525b62f0a030c00b179a319463f8c7d00c2312a012c075001a00f411681850016001c5a280250c1a2f5463f826d188500f6006830d00463b2c01e4041986e2e9c6f68bf4807b01d400695190016001c1868023096200f45ea8c5318fe301c0468c77079601049e98c8b03260514621403d801a0c3401184b100ea002c0038b452a32181c01280c900f600f48e995070126002c03d8083011601865ff8163187500f6003800d00ea002ca8c802500f60c3401184b10c0e03245a2803d07c60bfc1bf814520d200d449e8060807b002c03d808301162ec45ff803d18750096006830d004612c403a800b000e2d14306893d127e2684850802523a601641ec93d31b6a062c3ca82ed0102019c35f8360804b01d40058007168a183449f88ab127a26841868023008a00942f983d927a636d40c5879505da2e9c0418ded00ad024e1f182ff06fe41a487f408d829a31fa045c57d01ed01ee5e5857d179901e60dd860d127a427449f83d916a63e846a0942900f61b0c33b87970a96182498c80af092101d6271800c80d3181c1214019800e080a006c00d0032001c63482a117a1006600380db0116006400681f700ea0bc403c85c5163a300c0348c7302ca014e0298c3e80d30f0450b82cf00d224f4644909d28d608d203cc2f1061a008c1ee8079127a1844a83857f1a42317a03cc389213a3a5462082ff28d641a46454075811617bc006830d00460ab430a8a171806321c2598c888033001c3038203001a001c186802300ea2f446018bb5190e32241e08019187e17cc04b8c7b0af601e40fa8161018a49d203cc60709be3ef203ac3dd03c500361868023000e00340058075244a0d7c3c29515037e0f8c17f91750cca01e2041c00b0306319203ac30d0046001c03a92fe80f307341bf82ff0f0a020c7ab407587124bca006c785000e0c340118607035e01d42f0800d0cb21b940c480790162022c046835301020f2c63f814918ed02363038007014605cc80d830d0046487c1328493080a11142fd841509b9022e0038bd0810306f4625407980ea001c97f4067986e2fd49d48c4080b304c45e4405587960f446194045801631941198bb0804b2f245ce8ded17790046149810d092e034c05b400d8c6a18dc0b34007800e0c3401181c10021001e02a838b06fe001c006822d01160614186802309622e2c01281eb006a17ac0224055800e0034045830d004612c402a8113137a3b4ca764055861a008c699805505fe0c34011939f001a001c117878b07d20164018829321dd01661118259059a0b4c1ae808c80ab0c340118d33061a008c006807906aa1ae4003808b045a019c0f580350bd606140058b8b07d2016404082d30e121c6c10c826528ba1e5402a407981160034003822d00ce07ac01a85eb030a0c3401184b117160112033c007001a0c3401184b10c0e019c18680231a660c34011800d0962001c045800b0f1601e2012c00b0a3e17ac0c280ef004a03c2046c77f0685022e271800c81031e2c12d832f28ba09dc040407987d2181c03c408192e20a0203cc059232a0822033c165041101962e385c317590036032830d00460034005811300ce06dc38990e10ad24f1c4b886f680cf019400681f103d600242f5806706fe0e2c03c8185008901e6032800b061a008c699806706fe1914003838b275e509a033c30d004634cc003800d03d6019400581f102261e2c1f481c10c0e01e4033819f00b2020442f864922f23172040c7ff0115019e3c583e900ce217c3fb87f1030243e416640678ffe019a03cc30d004634cc032800d000e07ac00485eb0016044c3c583e9038215ec0008081033e016403c808b842a0eba040c007000215ec18680231a66019400681eb001217ac005811300ce01e60c2860d00db24fc455815080cf0fa42cd9427026605b402c406589ca003202ed44b127d012e6748345011602a403240258c1e24f44d0810500ad003603380250016061426285eb0c1e24fc4558151004a019c0f68c4f00960e2c0068bea8097001c769942b001613142f581850f160c3401183e9279226f40258453036e4f8c0558038804b019c0e080070a920c340118d33024a507c2ed878b07d2181c01281ed02ca348480d885f00b2000435091950c6a108c10c865f238a4df4075805d02322f82012c493038215243018d33024a176c3c583e904120e241fd807900da4e0c0d9805909ba009419780012182149203cc30102ed01b61f481c105fe4e7c0a582270119019e003830d0046181c7c48d330c063dec10480e50a5605041534009801631ea003c00909e2001a030d50300161834167950718c62ebc0238bfc80ab183c49e89a101da00e601c8c06808b183c49e893f134222ac02b8105048d00d6005802d832a2ec2003c30d0046)))) (q (q (ReplayFast.packedGroup 6 0x13145e98b1f200a13e484e80c9127a12ec10d402d805a07b48858c19005a00ac03780070166442c6018bb5010207c458e408183720a143fd910b27be22a48b88849248a30fa037d10b190d00b642491110c2a001c8858c1900e230b40d8910b17a20204016806f03ee2c22016c3bd0ff60f54885828518f600b461f408187aa301463e8c41050a0ee40c98ea1005901c600892fa807b00f4586404d988e3124060827f09d23112025c761009a002c00f83b911be01c40b08545036a13a41c3804b05ce2f82038c18706320be461c40658bd60572030c0bd0b9a34da029c1c10bb60c7429a85050b1a15742168478806b30641708bea805b06ec04b402583721fec0e9401b8b8a1fec2f58060802313940058011004a31ea008c011004a31a2008c0250012004400d85ef1092444411b40258012442c0084009804a004400d800b006a31fc0048c1503ee31f4016945717610026008801b006a00940058c7f0bde002c0038c29001231f41de83d901a6037c84e89a1001e076c9d98123187500d62788c89002200d427881f70022009400d8c690bde068c0298bb5008e300a029cbb7010e301201ac4f1000e30b42788c89002213c460c803503ee2ed201ac01b0be600441dd8c690ffa0f542f781bb187e037c1ed8383213a26840ee81db05824eca012c4f10022006c0048f8901a2014ca50801183fe001c012803500223b2c6164011803617bc1d880650012004461f80351d7a0092032c0251d9600d62788035007f001c616403589e200d400d8c1901ae321a01ac00b006a13c463d4035800e009400d803509e230b42f783b1002200fc0938bb4807f17bc07682db056e2fd201ac0fb004b02040128c531912006c2f7800b18fe001c61883b10022310c6368035180e00fc64580ab18c20b9404d8bee807f002c636801b011e2ee401f8507011900d600d85ef001631fc0038c31076200440f28c42804b00d46278007006a308406a8c470036019462883bd004a00d400d80d50be630cc62380710101019601a801b188e03542f98c330102093c0478064806b0204003801b0bde002c01a80c9011630946328083076201b447b893d281618341b8857f0149022e00384f1185a13c401a80c90102006c1d88009012a024407f808b132502562f98c3e8123006c038c5ef2202037a036c07b27560dac04e4035806a31a401a801b010602040eb80ba806b006c04080070bde002c2e184f100da30a42f98def183e24f415c807b006a2fca036c00b18f60ec42e1801b00da01c404585c3003617bc87f408b8be601ec04e803504dd01c600d85f300e230fa036c06d003617cc15c8c3e804b2fdc04a8024810302042788c88810313c46278c690036170c0458c1880cb2ea45fb8ded010200fa00dc09117a20194885809100ca2174a40801a812307c4032c06509e22f42032c1eb0c0e080c27880ad189e002c63d806518d201b62f5806d1bdd01967a080910e120194a898c88815b13c4072800b18f62ed406285eb015a03b6608808717e103160628c4f00ca002c5da8c7b0bd603b4003813681db306430783c901ba321a062c009189e32245da80650bd6031408a83b10372002c307893d127e25244558879039201241b8830f17d6036c07583e50426116a075cc15181a30740338c0a80c7318c0318c6a81cb008c0158bc081c30ed40dc80e101b622a44c99447212903861878311209103761dd893f11c2252206dc3d70ffa150a06bc5c50ff60f2c2f781bb076253a430782b1127e252444c90a110f24794188940a815717ac05540d58016312a010c1bf0041034e0058c6481a3546400240379f1e00da066c1c306f503260c2800480470c3401140c581a2040205bc5f5096502c69eb92e4815f183c49f88ab21420354019405d8776017203ec07d132501762e0816b0bde0174306403f8bde170c01f40ab8afe2492054c5ef09f212ca04ec5ed0139028e09582ce813b0f3413e4079934a22dc49f80790c19025e17c83991d29025636e899300f6033a049c7fd0afe0182045d4e90576544a040c8a900f742744d080798a8e50a2008c36d002101d634e860e80cf17c484b877280c715f42514061819e1b6c03c4055882a1014169403587960ecc2f7860d04fa00d4031893c806b0ecc2f7823b0c19009e07e84a880331aa43f94011832605f2006c8572859001e006830d004600f40038607002209ac10183e3051a06fc17e4011807a00341868023051a001c303806100ea004493e821d001606145a2801904f2097c369802700aa02041b08e5f076e20444c9899d213a268447a86130c1a4bb46da808c804f002c5e68bc500f600d200dc00b168a2f245e68bd503f62f0a008c00d061a008c01e939500ea0184006830d004600f414680070022002c03380dd064e0844155863d0d8e1b4c78083c517a202041b0820f1cbd0046303807500c2217c006830d004600f414680e10022084415580a10dd2006474885e31e3a13dc01394bd086a0a7c0888597243e129400d83a68033181c030801880eb0184006830d004600f4003807505ee4bfa03ac00d061a008c01e828d0bee01840038607021e019c06e82790a8a54640b0800901ee15f41678503127a24fc84e89270356148401a8083081e13ac0ec406780ca019c029806700ca2f545e28bc300e70f3410540678016) (q (ReplayFast.packedGroup 6 0x5c00c8b1900163e3c58e4019802e006400b8003164217cc587800f163900660f68b04802f006400b8b1c8033009c58f800316422c441e685ed007a002429f8067161e00645848b1d00362c140908b0706e2030c72f81090dba13d458a401b804e2c7c58885c500062c8400c8b09163a14fc01e83b1004642849d48b150126006a00ccb1100322c5c0018b21007a019c5878027163e00ac08d8b048057000c590803d00ce2c3c2e283b10012426c583837100da23dc0244027804e2c6400582531639009e5888019162e191c58e401980062c8401e8067161e0f341d880090b8215f404e813b16a60dac1b887950e121a245834017841a2c62009c5950031002601a805b0026138c00b800900b9005e00b81eb001200ac0e080031616017c60981ed004e3034075811b14f1017e00b81ed0012005c0f58b0b006a022c00b802b001230340518c1b04aa3b7a02dc01100122c2a01ac0091831004e01a800980fe005c00483df00be00ac04d80130d3e138ca3e82e117c5004e03b800900263e2411580170382009c04d805f07ae3edc00780848027026c03f81290012017c2f680170056027c34f801302de034c7c7802512b64f645fe4025a7b23012009c69f0b8e21741eb85ed00ea318c7c78c7500b62ff49ee80251fe215ec0d080131055016e6318f8f18ea281c2f6829909ea016c25d8c56813f026c00b800900ee017c2f6802b175e027c5d8800b09d23e3c5d581d5176d027e2e0853f014615f45db8d872942021204dc07f0252002403b805f0bda005c01581c10136009c7c4822b098a285c5da8c870d3e183c49f8f1700b5026e0948bb518e601d40b78330812f2edc2e68c7480ff002402f801703e2025c2f6800b162a2c7458c80df1342003c112400980ee181c8f4800880b70ef41eb893d127e2684850882d1056203c408870d0e161e5c3b385b0801301dc02f8017005601fc04d83bd0b8a0f5c2f6800300122c545818b1101be06e407080db00b60c4c0cb407f80ee005c015807f0137139404bc4e3163901fe001800900162c745818b11163e2c6416d807516120d9c58b4077802e07b403f807705c6138c627407f802e01dc094805f0056002c28f807f0b8a028c04d809f0236025a04fc3d705c604a4005851f041630ca04dc2e3189101fe03b807f012f0b8c110407f80ee01fc12a82e318a101fe1718c4e80ef01dc00b81eb162201fc0b7809e80ff005c0f5805f005601fc0518b1700ce2c3c08d809e812713d4084407f802e07b403f408b841a007a03fc011163a2c7c12a933880ef07b400b405f8006017c03b8b21002e314c1ef807928fa066203cc003191101de001807f002d017e03b8003002e00ac03c805f1772256c63b85db0b8a0f2406e808b00ca183a045c01700560ef418680030a0a06b42c688f927d60e3c1f9408180060024403800b098a17ac2e28d99052e02c46554079800601dc645801700f2314c16d8c070aaa322203cc003005e301c16e81f1164101de02f801700d200aa03ac0810b9901a603480030012002c5dc8c6d1642019403a40698006171c2e18ca680bf005c00181eb03e6071c0eb80032199005e0088017177e4bec03b801700be01a411883d702de01e42e28fb70f3e2f0c171800f1789020e5e580a3178101e612a8bd280d3005c047405f960a005e00b92fa804717bc03c401780d2008c03b81bf0106022c02f80170bde00d404b849f09ea306c2e283bd181e024c5f8408b80ee020c303816f011617cc103800f1815025e1ec801704e6304460d867f012b0ef43fe85ef037624f449f89a100f6032c850882d1056033c407879b0f2e024636187670c61020e0df802300be01dc00188d3001e024435d84e30105024603b88d3001e138c04885f3161d022e271809080d34bec011864700ed017e00f80278a92002a011c077004e008c271800b098a017c045801680bf002c04b84c48047009c03b84e3001613140118b17161a028c58f40438006171c2e08caa804f009c0348076804f002c01380230122010c02e86bb012e034a02ec01718221a7c5d14043962e2c64586805d1605009e00585ef037601dc00f80d101221ff41ec8095012e304460989e70cfe15f428183331c5a399c7db804327a624fc98c866d0da61b143cb805f01f2063c48f89270352009a04bc0d10d7608e459d409581a202441ec800b003e2c5c585857d027e0aec66b4091800631b460e86bb164101de03b8bd0811f000c5ea407780ee3062045cc130146306a03bc0770b8a321c03b86190b8231ca03bc4f9163901be0018bb8806b3074001c007002201dc01a81ef00de000c3038f4680ef000c01a8c2080df004401a802b00dd00d603b803480bb15f402e4077802201bc8f6808b010e01da046c00b011a147a045c06f23da01bc03b808b163a05bc2e285eb0c1e252443c877305c6306461f819b06c502360518c72811701bc07a8c8680ef0044001807700dd0206455824880e302040384087963a0ba46014081975216dc623407186562e0a037c00311a500d600894ed00070d24001402d851a42ec67a85708007000c42183e107fa1e04a654003800607c48858b1d1a3600d2001c02d00e207dc00184c50bd601bc5df8c1b0b8a183c49e8849213a3a548888c0a80df01c40fb910b00de171419b8b1c80df00b403881f70006) (ReplayFast.packedGroup 6 0x92c28e82cb06c900c600a80270052171c015802f0042131400585050b1a176c9f580331626023a017c00902de146c650402b8006322a014c023001a003c5da4017801a2eda000c001002d009e00a8f890045008600185eb16424f7460340178052080200ac00d002e32a400480210bda183449f88ab004e0eec0e58d890b9a02e404b8015019e3a3436990bb17f9009e00680170042009c5d7402983820f8c14690bb075e039c06c8305072202240184027801a32a42f6860d127e22ac25380968043005c00f801b004222cc4cf8003069e322a00ec5f1174d005e00e85ed002e00a40b7800d0b8e183449f88ab1b12173400a93dd17f9005e013801d0bda005c0148075162e31249ee802f17f900a60118017005e3e3c006801d160617b4006811c804f0fbc011401b8006006a00ec1430039008e00694ec803b007400f802182de0034021800300c22c8200fc00d00dd007600680031772006e03a8c76802f00340059503002e13142f5860d127e22ac00d800b098a003404b80a3175e2c5c34f8c628037003400185590146020200bc00d2a06002400985ed0c1a24f449f89a1115600642f8801707620f3409d809d16a61e541b583710e12006c00e824f008100761b8836b001a0024344806b17c61a7c583401b803217c461f80090d120d8c5834017801a540c00985ed0c1a24fc4558017003300340b78044802f0034a8180130bda183449e89a10be2005c5d38b0f0d3e30da00bc01329420034a8185ed0c1a24fc4558070802701a4006c009002e001c009801b003a308400685f903c1003600c800d000e006c61785c5003a308400b81290012002c00f82e92a262d045f982eb0e121e7c5ed9493183d007600c801b000e0024009801d184a17e45f9800d185e27b415680b700550076009800907ba0034003801b185e00642f6867f0a6224f45f9828d0042522460f80a71781006e0098019002e002400d801d0046171401385f90bda183c174894904ae2fd2013c019003a008c2e283b10036005c0948009055a002c00f806713e630dc33f9513168224fc3cd87972142203c04888108047007400c801b001a310400b812900ce131400584e30025007601185c50026003400c85ed002e04a4307801d041a131200ec93d1342008c2e2801b0032002415680030be200740f68bc307b20252011c00d18a2003400b801b03da2f4c009800907ba310400c85ed004230141dc92c1127a183ca3e82e70c35008600c83d30026003400b8129001205bc2fc879f01923eda00dc019002e006c01080230b8a0f340048fb71cce009c3ca87090131008e006801705d23012010c013001e006c01080190026005c00482ad13f22fdc05b8bc5024200d2010c01b001a006400b800918a230140f68bd327760d6a00dc0090036004e00c80170252004c010803f187e019c0b780868043003464380231806285c00c8c4f00120ab405b80208047005c094816f002600646278c3f0be60082009c0170252008c00980868047005c00c800d0026313c6438a171806171405480208027004c00483e3037e0a3430f8f1d01d20284000804f02ea0152009c00d0032005c09480090192004ca89870906c6524c0434013989e0e0c01c8023001a032400c85ed002e183c49f90a100521c0c06485ed0252183c49e89a100120f8c3038db5099241a43ca824b060e3424280842d002500e6004828d001a032400c85ed0c1e24f41f18c4f29120082014c1ed00b1008e00680170252001c0118c2d011a321a011c00d019200642f680170252183c49e800b003e00241f18023007e0324307893f214203fc0314023801a0064004828d03da5224003808317a5003601184e30012005c094802302e2021c0064023801a006400b81290012002c00f80230052093c32380d100e60ba45fa4029801a005c094802307de0024303824f040e0484013c2e905d62f5a011c0170252002c00f800d0032001c01180270b8630940338c36804f0f347db879f187d008e00b8129001a021c013800d07de008a006c02909c600a42f280190bda001c00b81290012000c005801f007200dc42b800d1c120dac1998647263e0e0c39d87e101a2183c49e893f134217c402b804b183d00e601480190bda005c004824f1c5a191c5fb86d3009900d61738bde8053005c004802902e2313c6018855263e0b9c5f5402b83da2f02014c0170252002c00f8019001231a4627867f10aa24f44d085f1187e0e0ca1640278c5e0022011cff5002d00860f68bd08033000c00c800300422f54230800318da170c00b800b00ca183c4a4887900422f540038c3100121dcc6218c89014e0ba46034021802e04a430381d7040e005c001800907ba00846038c8928fa008a010c003000e30c40138c8b077a0084004828d1d521b4c157402783ae005c0948607040e000c0108f8f191100862f78003002e04a4004800b18da007c2e1860f127a427474a8c43004200e400d8c888043000c00b81290016007c63685c30bde183c49e909d1d2a310c0048021180e0ba46298c8910ae0e04011c2e717dd00860eb81290c0e081c1f181bf051a187c06687ff0042031c0148415080a038c050401b88fa1c9c1f18309217d00662718c88802f00440df801700322c6400581ed160a006c58f854900062c8401e8b17094e388403e80b48037))) (q (ReplayFast.packedGroup 4 0x183a00ec015002600042bd800b098a15fc007801b0bda002458a804701be2c2403d8b1d24522c1200dcc6b0d3e2c7a007c00b098a00345db8bad175619fc49e8bb513421adc2f88135174e003c5d440138026138c03c4017883e02ba00ac011002a000400488551f124c7c00b801b02de429200dc5eb0afa006c58b869f18c6258c00cc57d17fa4f6458b4017802a3e24000800d017e005c7c78bb4802f002c5d840158022008a000c011002a009c000801f0bda005c2e3860d127a24fc4d088ab003a00bc01084c50032176c0d64021800617c402b93df161d00762f685c70c1a24f44d08b1f18824f742f8816f1809005e00f85ed002a009c00680170b8a0ef4306893f115642844078761003a131400c85050bb616349a28fb500a205fc0e18548803b009c000801f002e17142f6860d127a2684006801c803f0054013800d003e171c015802f0042131400585050b1a176c019893f0c1a17bc029808e8003009c00a800d004600a42e383bb006217b4306893f115642840e58d8901720584000802f019e429c19d86d30ec200d49ee802d17f500d685090a70ec222ac2e381cb001a0cec6c4816101722c54016cdfb284500062e385ed0c1a24fc45581cb01720e0c00483e3001a181c58f869f27ba31ac6028001051a00b437c863f0f6a) (q (ReplayFast.packedGroup 3 0x600380110016000c2f6800900020032004c00102de17ac0058003001200bc2bd857d0afe00f46138c230d26005c61240098002008c0078009006e30ba007c0011859003601e93d917e5002e000800d1749000e0018c310003004400584e3002a0004009800b001e006c00c84c50b8e17b400e85db035a14ba00ec95b18e50066271857f0bda15ec00e801918ba005e2ed85c7002d00762e385ed003e002200dc5ed163e006c0b78024803715fc10d400f80160054000800f098a08340068bb4801f00342bf8bab09ea2ed2005c013002a00042bd800b098a15fc007801d0d3e006c06485ed001a002401d801f8a36) (ReplayFast.packedGroup 0 0x1400184e3000100162708002800300046404003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38893 : (runProg 6 (evenMask 217) (s38893,get4 s38893 0) p38893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h82 h88 h94 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s38893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3147 93) 109),(R Z7144 u64 64),(R u1 Z3 1)⟩,⟨(R u80 (R Z825 u76 76) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4961 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6066,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z141,Z3353,(R Z7822 u64 64),Z141⟩,⟨(R Z1040 u88 88),Z4388,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,(R (R (R Z5047 u12 12) u56 56) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z6254,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3620,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1286 93),Z4732,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2082 104),Z5381,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2783,Z6554,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u76 76),Z3850,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1444,Z4850,Z1444,Z1444⟩,⟨Z2253,(R Z5703 u56 56),Z2253,Z2253⟩,⟨(R u124 Z2983 124),Z6704,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z3209 u94 94),(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨(R u82 Z928 82),(R (R Z4117 u12 12) u76 76),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1754,(R (R Z4980 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6106,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,Z3424,Z190,Z190⟩,⟨(R Z1120 u18 18),Z4516,(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z1931,Z5150,Z1931,Z1931⟩,⟨(R Z2652 u60 60),(R Z6291 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3672,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1337,(R (R Z4750 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2158,Z5434,Z2158,Z2158⟩,⟨Z2820,Z6582,Z2820,Z2820⟩⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,⟨(R u93 Z1492 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z5842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u60 60),Z6812,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3293,Z7699,(R u65 Z62 65)⟩,⟨Z969,Z4220,Z969,Z969⟩,⟨Z1799,(R (R Z5000 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6152,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3498,Z263,Z263⟩,⟨Z1164,Z4593,Z1164,Z1164⟩,⟨Z1969,(R Z5243 u56 56),Z1969,Z1969⟩,⟨Z2681,Z6438,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z390 80),Z3760,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1376,Z4788,Z1376,Z1376⟩,⟨Z2191,Z5514,Z2191,Z2191⟩,⟨(R u104 Z2872 104),Z6638,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4012,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,Z6851,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7752,(R u1 Z100 1)⟩,⟨Z997,Z4305,Z997,Z997⟩,⟨Z1834,(R (R Z5020 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3566,Z289,Z289⟩,⟨(R u24 Z1207 24),Z4668,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5330,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1408,Z4815,Z1408,Z1408⟩,⟨Z2225,Z5557,Z2225,Z2225⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4060 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1583 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z6018,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3093 124),(R Z6900 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3175,(R Z7247 u64 64),(R u1 Z7 1)⟩,⟨(R u80 (R Z829 u76 76) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4966 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6078,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z163 u12 12),Z3373,(R Z7831 u64 64),(R Z163 u12 12)⟩,⟨(R u29 Z1057 29),(R Z4407 u56 56),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1862 104),(R (R (R Z5053 u12 12) u56 56) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2605 113),Z6266,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3637,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1299 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5402,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),Z3856,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u124 Z1452 124),Z4858,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2269,Z5742,Z2269,Z2269⟩,⟨(R u124 Z2987 124),Z6724,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),Z7598,(R u65 Z27 65)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4128,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1759,(R (R Z4985 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2495 49),Z6126,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3451,Z194,Z194⟩,⟨(R u82 Z1140 82),(R Z4540 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1947 u40 40),Z5176,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2662 124),Z6410,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨(R u82 Z1348 82),Z4766,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2176,(R Z5460 u56 56),Z2176,Z2176⟩,⟨(R u103 Z2827 103),Z6590,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z5874,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3028 124),Z6832,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3297 124),Z7725,(R u65 Z66 65)⟩,⟨Z979,Z4247,Z979,Z979⟩,⟨(R u103 Z1810 103),(R (R Z5005 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6160,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z269,Z3505,Z269,Z269⟩,⟨Z1190,Z4600,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5297,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2713 113),(R Z6448 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3764,Z406,Z406⟩,⟨Z1383,(R Z4795 u56 56),Z1383,Z1383⟩,⟨Z2203,Z5527,Z2203,Z2203⟩,⟨(R u104 Z2883 104),Z6648,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z694 u16 16),Z4028,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z5990,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3081 124),Z6865,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3323,Z7761,(R u1 Z104 1)⟩,⟨(R u24 Z1007 24),Z4328,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R (R (R Z5025 u12 12) u56 56) u76 76),Z1846,Z1846⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6212,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z293,Z3585,Z293,Z293⟩,⟨(R u24 Z1215 24),(R Z4679 u56 56),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5352,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2770,(R Z6530 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z476,Z3816,Z476,Z476⟩,⟨Z1412,Z4820,Z1412,Z1412⟩,⟨Z2232,(R Z5582 u56 56),Z2232,Z2232⟩,⟨Z2965,Z6678,Z2965,Z2965⟩⟩,⟨⟨Z776,(R (R Z4067 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,(R Z6026 u64 64),Z2382,Z2382⟩,⟨(R u124 Z3097 124),(R Z7008 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3182 u64 64),(R Z7286 u64 64),(R u1 Z11 1)⟩,⟨(R u82 Z920 82),(R (R Z4101 u12 12) u76 76),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1729,(R (R Z4970 u12 12) u76 76),Z1729,Z1729⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6086,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3385,(R Z7848 u64 64),(R Z167 u12 12)⟩,⟨(R u93 Z1077 93),Z4447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5082,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2615 113),Z6274,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3644,Z332,Z332⟩,⟨Z1311,(R (R Z4740 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2133,(R Z5408 u56 56),Z2133,Z2133⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6567 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,⟨(R u29 Z1468 29),Z4874,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2276 124),(R Z5784 u56 56),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2991,Z6739,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3242,(R Z7617 u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,Z4152,Z941,Z941⟩,⟨Z1763,(R (R Z4990 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u49 Z2502 49),Z6133,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),Z4556,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 Z1951 104),Z5196,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u124 Z2668 124),Z6422,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 Z365 24),Z3724,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1360,Z4774,Z1360,Z1360⟩,⟨Z2182,Z5474,Z2182,Z2182⟩,⟨Z2831,(R Z6597 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3975 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z5954,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3032 124),Z6841,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3301 124),Z7734,(R u65 Z70 65)⟩,⟨(R Z984 u81 81),Z4272,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1820,(R (R Z5010 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z6168 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3531,Z276,Z276⟩,⟨(R Z1197 u88 88),Z4615,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5308 u56 56),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z429,Z3771,Z429,Z429⟩,⟨Z1394,Z4802,Z1394,Z1394⟩,⟨Z2210,Z5532,Z2210,Z2210⟩,⟨(R u49 Z2902 49),(R Z6652 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z710 80),Z4044,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z4933 u12 12) u56 56) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z6002,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3085 124),Z6871,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,Z7779,(R u65 Z118 65)⟩,⟨(R u82 Z1018 82),Z4343,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u104 Z1850 104),(R (R Z5037 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2577 49),Z6222,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z3595,Z297,Z297⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z4693 u56 56),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5362,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2775,Z6536,Z2775,Z2775⟩⟩,⟨⟨(R Z483 u12 12),Z3823,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,Z4826,Z1424,Z1424⟩,⟨Z2237,(R Z5594 u56 56),Z2237,Z2237⟩,⟨(R Z2970 u60 60),Z6683,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4072 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u24 Z1611 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2394 45),Z6036,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3101 124),Z7101,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3205,(R Z7382 u64 64),(R u1 Z16 1)⟩,⟨(R u82 Z924 82),(R (R (R Z4107 u12 12) u56 56) u76 76),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1735,(R (R (R Z4975 u12 12) u56 56) u76 76),Z1735,Z1735⟩,⟨(R u104 Z2478 104),Z6094,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z183,Z3405,Z183,Z183⟩,⟨Z1095,Z4476,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5101,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z6284,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3651,Z340,Z340⟩,⟨Z1330,(R (R Z4745 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2151,Z5420,Z2151,Z2151⟩,⟨(R u103 Z2816 103),Z6576,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z536 u12 12),Z3876,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1483 29),(R Z4899 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z5801,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,(R Z6763 u64 64),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3261,Z7690,(R u1 Z39 1)⟩,⟨Z960,Z4196,Z960,Z960⟩,⟨(R Z1788 u39 39),(R (R Z4995 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),Z6144,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3463,Z247,Z247⟩,⟨(R u24 Z1155 24),(R Z4573 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1962 104),Z5207,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u124 Z2672 124),Z6430,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u104 Z383 104),Z3735,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1365,Z4784,Z1365,Z1365⟩,⟨Z2186,(R Z5495 u56 56),Z2186,Z2186⟩,⟨Z2867,Z6630,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3992,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5962,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,Z6845,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3306,Z7739,(R u1 Z90 1)⟩,⟨Z989,Z4292,Z989,Z989⟩,⟨Z1827,(R (R Z5015 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6192,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3550,Z283,Z283⟩,⟨(R u24 Z1202 24),Z4652,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2021 103),Z5318,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2751,Z6512,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z4809 u56 56),Z1402,Z1402⟩,⟨Z2220,Z5544,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4053 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z6010,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3089 124),(R Z6877 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R Z7786 u64 64),(R u65 Z128 65)⟩,⟨Z1025,Z4380,Z1025,Z1025⟩,⟨Z1854,(R (R Z5042 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2587 49),(R Z6232 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3615,Z302,Z302⟩,⟨(R u29 Z1255 29),(R Z4713 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2070 104),Z5376,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2779,Z6546,Z2779,Z2779⟩⟩,⟨⟨Z502,Z3843,Z502,Z502⟩,⟨(R (R Z1439 u12 12) u60 60),Z4839,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨(R u124 Z2976 124),Z6692,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4077 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u80 Z1651 80),(R (R Z4956 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2411 109),Z6052,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3105,Z7128,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3150 93) 109),(R Z7157 u64 64),(R u1 Z4 1)⟩,⟨(R u80 (R Z826 u76 76) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4962 u12 12) u56 56) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6068,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z148,Z3355,Z7825,Z148⟩,⟨Z1042,Z4395,Z1042,Z1042⟩,⟨Z1859,(R (R Z5049 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z6256,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3632,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z4733 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5386 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6556,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u76 76),Z3852,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u124 Z1446 124),Z4852,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2263 u60 60),(R Z5713 u56 56),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z2984 124),(R Z6706 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3211,Z7588,(R u65 Z23 65)⟩,⟨(R u82 Z929 82),(R (R Z4119 u12 12) u76 76),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1755,(R (R Z4981 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6108,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3427,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u82 Z1127 82),Z4531,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1943,Z5158,Z1943,Z1943⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6292 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3674,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u82 Z1341 82),Z4754,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2159,(R Z5439 u56 56),Z2159,Z2159⟩,⟨(R u103 Z2821 103),Z6584,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z5848 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R Z6817 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3294,(R Z7704 u64 64),(R u65 Z63 65)⟩,⟨Z970,Z4231,Z970,Z970⟩,⟨Z1800,(R (R Z5001 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3500,Z265,Z265⟩,⟨Z1165,Z4595,Z1165,Z1165⟩,⟨Z1975,Z5271,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3761,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1380,Z4789,Z1380,Z1380⟩,⟨Z2197,(R Z5517 u56 56),Z2197,Z2197⟩,⟨(R u104 Z2874 104),Z6640,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4023,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z5980,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z6852,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z998,Z4309,Z998,Z998⟩,⟨Z1838,(R (R Z5022 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6206,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3575,Z290,Z290⟩,⟨(R u24 Z1209 24),Z4671,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5336 u56 56),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2764,Z6524,Z2764,Z2764⟩⟩,⟨⟨Z465,Z3810,Z465,Z465⟩,⟨Z1409,Z4816,Z1409,Z1409⟩,⟨Z2229,(R Z5568 u56 56),Z2229,Z2229⟩,⟨Z2952,(R Z6672 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4063 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6020,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3094 124),(R Z6970 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3176,Z7250,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4096 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4967 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6080,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z164,Z3375,Z7835,Z164⟩,⟨Z1065,(R Z4408 u56 56),Z1065,Z1065⟩,⟨(R u104 Z1863 104),(R (R Z5056 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2612 113),Z6268,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z3639,Z328,Z328⟩,⟨(R Z1304 u81 81),(R (R Z4737 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2121 109),(R Z5404 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨Z512,Z3857,Z512,Z512⟩,⟨(R u124 Z1454 124),Z4862,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2270,Z5768,Z2270,Z2270⟩,⟨(R u124 Z2988 124),(R Z6730 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R Z7604 u64 64),(R u65 Z28 65)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4132,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1760,(R (R Z4986 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2496 49),Z6128,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4547,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1948 u40 40),Z5177,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2663 124),Z6412,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z354,Z3716,Z354,Z354⟩,⟨Z1349,Z4767,Z1349,Z1349⟩,⟨Z2177,Z5463,Z2177,Z2177⟩,⟨Z2828,Z6592,Z2828,Z2828⟩⟩,⟨⟨Z558,Z3886,Z558,Z558⟩,⟨(R u93 Z1497 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z5914,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3029 124),Z6833,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3298,(R Z7726 u64 64),(R u82 (R u65 Z67 65) 82)⟩,⟨Z980,Z4248,Z980,Z980⟩,⟨Z1811,(R (R Z5006 u12 12) u76 76),Z1811,Z1811⟩,⟨Z2522,Z6164,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3506,Z270,Z270⟩,⟨Z1193,Z4603,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5299 u56 56),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2714 113),Z6494,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z4798,Z1386,Z1386⟩,⟨Z2205,(R Z5528 u56 56),Z2205,Z2205⟩,⟨(R Z2888 u88 88),(R Z6649 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z695 u16 16),Z4032,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z5992,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3082 124),(R Z6868 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,(R Z7762 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1008 24),Z4332,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,(R (R Z5027 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6214,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z294,Z3589,Z294,Z294⟩,⟨(R u24 Z1218 24),(R Z4680 u56 56),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5353,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2771,(R Z6532 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨Z1413,(R Z4822 u56 56),Z1413,Z1413⟩,⟨Z2234,(R Z5583 u56 56),Z2234,Z2234⟩,⟨(R Z2967 u60 60),Z6680,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4068 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z4948 u12 12) u56 56) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),(R Z6028 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3098 124),(R Z7021 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3183,(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨(R u82 Z921 82),(R (R Z4103 u12 12) u76 76),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1730,(R (R Z4972 u12 12) u76 76),Z1730,Z1730⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6088,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z173,Z3388,Z173,Z173⟩,⟨(R u93 Z1082 93),Z4451,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5084 u56 56),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2616 113),Z6276,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3645,Z334,Z334⟩,⟨Z1317,(R (R Z4741 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2136,(R Z5413 u56 56),Z2136,Z2136⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6568 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨(R u29 Z1472 29),Z4883,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2280 124),(R Z5785 u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2997,Z6741,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,Z3258,(R Z7622 u64 64),Z35⟩,⟨Z957,Z4156,Z957,Z957⟩,⟨Z1765,(R (R Z4991 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6134,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3458,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1152 24),Z4564,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 Z1954 104),Z5198,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u124 Z2669 124),Z6424,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3726,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1362,Z4777,Z1362,Z1362⟩,⟨Z2183,(R Z5477 u56 56),Z2183,Z2183⟩,⟨(R u103 Z2832 103),(R Z6598 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3976 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3033 124),Z6842,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u124 Z3302 124),Z7735,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z985 u81 81),Z4273,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1821,(R (R Z5011 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6172,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3545,Z277,Z277⟩,⟨(R Z1198 u88 88),Z4616,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5313,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2734,Z6506,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z4803,Z1395,Z1395⟩,⟨Z2211,Z5533,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4048,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1566 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z6004,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3086 124),Z6872,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3331,Z7780,(R u65 Z125 65)⟩,⟨(R u82 Z1019 82),(R Z4355 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u104 Z1851 104),(R (R (R Z5038 u12 12) u56 56) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2578 49),Z6224,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3596,Z298,Z298⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z4695 u56 56),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R u104 Z2067 104),Z5363,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2776,Z6541,Z2776,Z2776⟩⟩,⟨⟨Z491,Z3824,Z491,Z491⟩,⟨(R Z1435 u60 60),Z4827,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2238,Z5618,Z2238,Z2238⟩,⟨(R Z2972 u60 60),Z6684,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4073 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4953 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z6038,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3102 124),(R Z7106 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u94 94),Z7390,(R u1 Z18 1)⟩,⟨(R u82 Z925 82),(R (R (R Z4108 u12 12) u56 56) u76 76),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1736,(R (R Z4977 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z6098 u64 64),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z186,Z3413,Z186,Z186⟩,⟨(R u24 Z1099 24),Z4480,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5111 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6286,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3656,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1332 u18 18),(R (R Z4746 u12 12) u76 76),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2152,Z5422,Z2152,Z2152⟩,⟨Z2817,Z6577,Z2817,Z2817⟩⟩,⟨⟨(R Z537 u12 12),Z3877,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1489 93),Z4903,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5805,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3016,(R Z6778 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,Z7691,(R u1 Z40 1)⟩,⟨Z962,Z4199,Z962,Z962⟩,⟨Z1789,(R (R Z4996 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3464,Z256,Z256⟩,⟨(R u24 Z1158 24),(R Z4576 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1963 104),Z5211,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2673,Z6432,Z2673,Z2673⟩⟩,⟨⟨(R u80 Z384 80),Z3756,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1368,Z4785,Z1368,Z1368⟩,⟨Z2187,(R Z5504 u56 56),Z2187,Z2187⟩,⟨Z2868,Z6632,Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4004,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z5964,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,(R Z6847 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3307 124),(R Z7740 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z994 24),Z4293,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1828,(R (R Z5016 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3555,Z285,Z285⟩,⟨(R u24 Z1203 24),Z4655,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2022 103),(R Z5323 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2752,Z6514,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z447 65),Z3795,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z4811,Z1403,Z1403⟩,⟨Z2222,Z5545,Z2222,Z2222⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4055 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6012,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3090 124),(R Z6880 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3341,Z7789,(R u65 Z129 65)⟩,⟨(R u82 Z1029 82),Z4381,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u104 Z1855 104),(R (R (R Z5043 u12 12) u56 56) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2588 49),Z6242,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z3616,Z308,Z308⟩,⟨(R u29 Z1266 29),(R Z4715 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 Z2072 104),Z5377,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2780,Z6548,Z2780,Z2780⟩⟩,⟨⟨Z503,Z3847,Z503,Z503⟩,⟨Z1440,Z4842,Z1440,Z1440⟩,⟨Z2242,(R Z5668 u56 56),Z2242,Z2242⟩,⟨Z2978,Z6694,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4079 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4957 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6058,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7131,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3151 93) 109),Z7165,(R u1 Z5 1)⟩,⟨(R u80 Z827 80),(R (R Z4088 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4964 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6074,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z160,Z3357,(R Z7826 u64 64),Z160⟩,⟨(R u29 Z1044 29),Z4399,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5050 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6258,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3633,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5397,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6558,Z2785,Z2785⟩⟩,⟨⟨(R Z509 u76 76),Z3854,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 Z1448 124),(R Z4855 u56 56),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5723,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z2985 124),(R Z6708 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3228,Z7590,(R u65 Z24 65)⟩,⟨(R u82 (R Z930 u81 81) 82),(R (R Z4120 u12 12) u76 76),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1756,(R (R Z4982 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6118,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3428,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u82 Z1128 82),Z4535,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R Z1945 u40 40),Z5163,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6406,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3675,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u82 Z1342 82),Z4757,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2164,Z5452,Z2164,Z2164⟩,⟨Z2822,Z6586,Z2822,Z2822⟩⟩,⟨⟨Z555,Z3882,Z555,Z555⟩,⟨(R u93 Z1494 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z5852,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3025,Z6829,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u124 Z3295 124),Z7714,(R u82 (R u65 Z64 65) 82)⟩,⟨Z971,Z4232,Z971,Z971⟩,⟨(R u103 Z1808 103),(R (R Z5002 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3501,Z267,Z267⟩,⟨Z1167,Z4596,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5294 u56 56),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u49 Z2693 49),Z6444,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3762,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1381,Z4792,Z1381,Z1381⟩,⟨Z2198,Z5522,Z2198,Z2198⟩,⟨(R u104 Z2878 104),Z6644,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4024,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z4926 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z5986,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3079 124),(R Z6855 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,Z7755,(R u1 Z102 1)⟩,⟨Z999,Z4312,Z999,Z999⟩,⟨(R Z1840 u40 40),(R (R Z5023 u12 12) u76 76),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 (R u82 Z2555 82) 113),Z6208,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z291,Z3581,Z291,Z291⟩,⟨(R u24 Z1212 24),Z4672,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5339,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2768,Z6526,Z2768,Z2768⟩⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,⟨Z1410,Z4817,Z1410,Z1410⟩,⟨Z2230,(R Z5573 u56 56),Z2230,Z2230⟩,⟨Z2953,Z6674,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4064 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z6022,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3095 124),(R Z6991 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3179 u64 64),Z7258,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4099 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z4968 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),Z6082,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3382,Z7844,(R Z165 u12 12)⟩,⟨(R u93 Z1070 93),Z4420,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,Z5057,Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z6270,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3641,Z329,Z329⟩,⟨Z1307,(R (R Z4738 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5406,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,(R Z6565 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z524,Z3861,Z524,Z524⟩,⟨(R u124 Z1457 124),(R Z4864 u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2271 124),(R Z5770 u56 56),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2989,Z6735,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3235 u64 64),Z7612,(R u65 Z30 65)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4136,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1761,(R (R (R Z4987 u12 12) u56 56) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨Z1949,(R Z5188 u56 56),Z1949,Z1949⟩,⟨Z2664,Z6414,Z2664,Z2664⟩⟩,⟨⟨(R u24 Z356 24),Z3718,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u82 Z1353 82),Z4771,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2178,Z5466,Z2178,Z2178⟩,⟨(R u103 Z2829 103),Z6594,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z559 u76 76),Z3922,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z5930,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3030 124),(R Z6838 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3299,(R Z7729 u64 64),(R u65 Z68 65)⟩,⟨Z981,Z4252,Z981,Z981⟩,⟨Z1815,(R (R Z5007 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R Z6165 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3525,Z272,Z272⟩,⟨(R Z1195 u88 88),(R Z4605 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5301,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2719 113),Z6496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z4799,Z1388,Z1388⟩,⟨Z2206,Z5530,Z2206,Z2206⟩,⟨Z2893,(R Z6650 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z696,(R Z4035 u56 56),Z696,Z696⟩,⟨(R u29 Z1557 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),Z5994,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3083 124),Z6869,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R Z7765 u64 64),(R u65 Z116 65)⟩,⟨Z1009,Z4333,Z1009,Z1009⟩,⟨Z1848,(R (R Z5028 u12 12) u76 76),Z1848,Z1848⟩,⟨Z2575,Z6216,Z2575,Z2575⟩⟩,⟨⟨Z295,Z3591,Z295,Z295⟩,⟨(R u24 Z1222 24),Z4687,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5359 u56 56),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2773,Z6533,Z2773,Z2773⟩⟩,⟨⟨(R Z480 u12 12),Z3820,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1414,Z4824,Z1414,Z1414⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨(R Z2968 u60 60),Z6681,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4069 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1595 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z6030,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3099 124),Z7029,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3195,Z7355,(R u1 Z13 1)⟩,⟨(R u82 Z922 82),(R (R Z4104 u12 12) u76 76),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1733,(R (R Z4973 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6090,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨Z177,Z3390,Z177,Z177⟩,⟨(R u93 Z1083 93),Z4452,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5087,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6278,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3647,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,(R (R Z4742 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2144,(R Z5414 u56 56),Z2144,Z2144⟩,⟨(R (R Z2812 u39 39) u56 56),Z6573,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z533 u12 12),Z3874,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1475 29),Z4887,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2282 124),Z5796,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3259,Z7625,(R u1 Z36 1)⟩,⟨Z958,(R Z4176 u56 56),Z958,Z958⟩,⟨(R Z1786 u39 39),(R (R Z4992 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1153 24),Z4568,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1960,Z5202,Z1960,Z1960⟩,⟨Z2670,Z6426,Z2670,Z2670⟩⟩,⟨⟨Z380,Z3729,Z380,Z380⟩,⟨Z1363,Z4782,Z1363,Z1363⟩,⟨Z2184,Z5479,Z2184,Z2184⟩,⟨(R u103 Z2833 103),(R Z6599 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3984,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),(R (R (R Z4917 u12 12) u56 56) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5958,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3034 124),Z6843,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3303 124),Z7737,Z88⟩,⟨(R Z986 u81 81),Z4276,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1822,(R (R Z5012 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6182,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3546,Z281,Z281⟩,⟨(R Z1199 u88 88),Z4620,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2016 103),Z5316,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2742,Z6508,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z4804,Z1396,Z1396⟩,⟨Z2217,Z5540,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4051 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1567 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6006,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3087 124),(R Z6873 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R Z7781 u64 64),(R u65 Z126 65)⟩,⟨Z1023,(R Z4356 u56 56),Z1023,Z1023⟩,⟨Z1852,(R (R Z5040 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6228,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,Z3613,Z299,Z299⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z4696 u56 56),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u104 Z2068 104),Z5372,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2777,Z6542,Z2777,Z2777⟩⟩,⟨⟨Z492,Z3825,Z492,Z492⟩,⟨(R (R Z1437 u12 12) u60 60),Z4837,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2239,(R Z5648 u56 56),Z2239,Z2239⟩,⟨(R u124 Z2973 124),(R Z6688 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4075 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),(R (R Z4954 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2398 45),Z6040,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3103 124),Z7121,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u94 94),Z7581,(R u65 Z19 65)⟩,⟨(R u82 Z926 82),(R (R Z4115 u12 12) u76 76),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1737,(R (R Z4978 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u80 Z2480 80),(R Z6100 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z188 u76 76),Z3417,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1105,Z4487,Z1105,Z1105⟩,⟨(R u109 Z1917 109),(R Z5123 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6288,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3665,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u82 Z1335 82),(R (R (R Z4747 u12 12) u56 56) u76 76),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2156,(R Z5427 u56 56),Z2156,Z2156⟩,⟨Z2818,Z6578,Z2818,Z2818⟩⟩,⟨⟨Z538,Z3878,Z538,Z538⟩,⟨(R u93 Z1490 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5806,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3017,Z6807,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3291 124),(R Z7696 u64 64),(R u1 Z42 1)⟩,⟨Z967,Z4208,Z967,Z967⟩,⟨(R Z1791 u39 39),(R (R Z4997 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3465,Z261,Z261⟩,⟨Z1160,Z4584,Z1160,Z1160⟩,⟨(R u104 Z1966 104),Z5223,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u124 Z2674 124),Z6434,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u104 Z386 104),Z3758,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1369,Z4786,Z1369,Z1369⟩,⟨Z2188,(R Z5505 u56 56),Z2188,Z2188⟩,⟨(R u104 Z2869 104),Z6634,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4008,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z5966,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3041,Z6849,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3308 124),Z7748,(R u1 Z92 1)⟩,⟨(R u24 Z995 24),(R Z4297 u56 56),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1832,(R (R (R Z5017 u12 12) u56 56) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6196,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3559,Z287,Z287⟩,⟨(R u24 Z1204 24),(R Z4659 u56 56),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2029 103),Z5328,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,Z6516,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3797,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z4812,Z1406,Z1406⟩,⟨Z2223,(R Z5547 u56 56),Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,(R (R Z4056 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1581 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6014,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3091 124),(R Z6882 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R Z7793 u64 64),(R u65 Z130 65)⟩,⟨(R u82 Z1030 82),Z4383,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u104 Z1856 104),(R (R Z5045 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2589 49),Z6244,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z317,Z3618,Z317,Z317⟩,⟨Z1278,(R Z4719 u56 56),Z1278,Z1278⟩,⟨(R u104 Z2074 104),(R Z5378 u56 56),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2781,Z6550,Z2781,Z2781⟩⟩,⟨⟨Z504,Z3848,Z504,Z504⟩,⟨Z1441,Z4847,Z1441,Z1441⟩,⟨Z2243,Z5696,Z2243,Z2243⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4080 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4959 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6060,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7136 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3158,(R Z7226 u64 64),(R u1 Z6 1)⟩,⟨(R u80 (R Z828 u76 76) 80),(R (R Z4093 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4965 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6076,Z2435,Z2435⟩⟩,⟨⟨(R Z162 u12 12),Z3359,(R Z7829 u64 64),(R Z162 u12 12)⟩,⟨(R u29 Z1056 29),(R Z4405 u56 56),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 Z1861 104),(R (R (R Z5052 u12 12) u56 56) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2604 113),Z6260,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3635,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z4735 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z5399 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6560,Z2786,Z2786⟩⟩,⟨⟨Z510,Z3855,Z510,Z510⟩,⟨Z1450,Z4857,Z1450,Z1450⟩,⟨(R (R Z2266 u12 12) u60 60),Z5732,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2986 124),(R Z6712 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3229,(R Z7596 u64 64),(R u65 Z25 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4124,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1758,(R (R Z4984 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u49 Z2493 49),Z6120,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3430,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1131,(R Z4539 u56 56),Z1131,Z1131⟩,⟨(R Z1946 u40 40),Z5164,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2659 124),Z6408,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z347,Z3708,Z347,Z347⟩,⟨(R u82 Z1347 82),(R Z4764 u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2171,Z5453,Z2171,Z2171⟩,⟨(R u103 Z2823 103),Z6588,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z5853 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3026 124),Z6830,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3296 124),(R Z7717 u64 64),(R u65 Z65 65)⟩,⟨Z972,(R Z4239 u56 56),Z972,Z972⟩,⟨(R u103 Z1809 103),(R (R Z5003 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z6158,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,Z3503,Z268,Z268⟩,⟨Z1186,Z4599,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5296,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u113 Z2708 113),(R Z6446 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3763,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1382,Z4793,Z1382,Z1382⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,⟨(R u104 Z2880 104),Z6646,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z671,Z4027,Z671,Z671⟩,⟨(R u29 Z1554 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z5988,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3080 124),Z6863,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,(R Z7758 u64 64),(R u1 Z103 1)⟩,⟨(R u24 Z1006 24),Z4316,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1845 104),(R (R Z5024 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2556 113),Z6210,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3582,Z292,Z292⟩,⟨(R u24 Z1213 24),Z4675,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5342,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2769,Z6528,Z2769,Z2769⟩⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,⟨Z1411,Z4819,Z1411,Z1411⟩,⟨Z2231,Z5575,Z2231,Z2231⟩,⟨Z2964,Z6676,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4065 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2381,Z6024,Z2381,Z2381⟩,⟨(R u124 Z3096 124),Z7003,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3181 u64 64),Z7285,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4100 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z4969 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6084,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3384,Z7846,(R Z166 u12 12)⟩,⟨(R u93 Z1076 93),Z4432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5076,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3642,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1310,(R (R Z4739 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z5407,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2809 u56 56),(R Z6566 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,⟨(R Z1460 u76 76),Z4869,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u124 Z2274 124),(R Z5775 u56 56),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2990,Z6738,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,Z7614,(R u65 Z32 65)⟩,⟨Z936,Z4144,Z936,Z936⟩,⟨Z1762,(R (R Z4989 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2498 49),Z6132,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3455,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1149 24),Z4552,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1950 u40 40),Z5192,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2665 124),Z6416,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u24 Z359 24),Z3719,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1356 u94 94),Z4773,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2180,(R Z5469 u56 56),Z2180,Z2180⟩,⟨(R u103 Z2830 103),Z6596,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z560 u76 76),(R Z3958 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z4914 u12 12) u76 76),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2320 109),Z5934,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3031 124),Z6839,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3300,(R Z7731 u64 64),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z983 u81 81),Z4260,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R (R (R Z5008 u12 12) u56 56) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R Z6166 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3528,Z273,Z273⟩,⟨(R Z1196 u88 88),(R Z4608 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5302,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2720 113),Z6498,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3769,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1391,Z4801,Z1391,Z1391⟩,⟨Z2209,Z5531,Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z6651 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4036 u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z5996,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3084 124),Z6870,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7776,(R u65 Z117 65)⟩,⟨(R u82 Z1017 82),Z4336,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u104 Z1849 104),(R (R Z5036 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2576 49),Z6218,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3593,Z296,Z296⟩,⟨(R (R u24 Z1223 24) u56 56),Z4691,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5361,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2774,Z6534,Z2774,Z2774⟩⟩,⟨⟨(R Z481 u12 12),Z3821,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1418,Z4825,Z1418,Z1418⟩,⟨Z2236,Z5592,Z2236,Z2236⟩,⟨(R Z2969 u60 60),Z6682,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4071 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1606,(R (R Z4951 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6034,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3100 124),Z7100,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3201,(R Z7361 u64 64),(R u1 Z15 1)⟩,⟨(R u82 Z923 82),(R (R (R Z4105 u12 12) u56 56) u76 76),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1734,(R (R Z4974 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6092,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z179,Z3395,Z179,Z179⟩,⟨(R Z1091 u81 81),Z4468,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1906 109),Z5093,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6280,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),Z3649,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1328 u18 18),(R (R Z4744 u12 12) u76 76),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2150,Z5417,Z2150,Z2150⟩,⟨Z2815,Z6574,Z2815,Z2815⟩⟩,⟨⟨(R Z535 u12 12),Z3875,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1476 29),Z4888,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2290 u76 76),Z5800,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3011,(R Z6747 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3260,Z7688,(R u1 Z37 1)⟩,⟨Z959,Z4188,Z959,Z959⟩,⟨(R Z1787 u39 39),(R (R Z4993 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z6142,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3462,Z244,Z244⟩,⟨(R u24 Z1154 24),Z4572,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1961 104),(R Z5204 u56 56),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u124 Z2671 124),Z6428,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u80 Z381 80),Z3733,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1364,Z4783,Z1364,Z1364⟩,⟨Z2185,Z5493,Z2185,Z2185⟩,⟨Z2835,(R Z6600 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z564,Z3988,Z564,Z564⟩,⟨(R u29 Z1504 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5960,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3035 124),Z6844,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3305,Z7738,(R u1 Z89 1)⟩,⟨(R Z988 u81 81),Z4288,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1826,(R (R Z5014 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3547,Z282,Z282⟩,⟨Z1200,Z4651,Z1200,Z1200⟩,⟨(R u103 Z2019 103),Z5317,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2743,Z6510,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z4807,Z1400,Z1400⟩,⟨Z2219,Z5541,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4052 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1568 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3088 124),Z6876,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,Z7784,(R u65 Z127 65)⟩,⟨Z1024,Z4368,Z1024,Z1024⟩,⟨Z1853,(R (R Z5041 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2586 49),(R Z6230 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1254,Z4707,Z1254,Z1254⟩,⟨(R u104 Z2069 104),Z5375,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2778,Z6544,Z2778,Z2778⟩⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,⟨(R (R Z1438 u12 12) u60 60),Z4838,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2240,(R Z5649 u56 56),Z2240,Z2240⟩,⟨(R u124 Z2975 124),Z6690,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4076 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u80 Z1642 80),(R (R Z4955 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2409 109),Z6050,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3104 124),(R Z7127 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u94 94),Z7582,(R u65 Z20 65)⟩,⟨(R u82 Z927 82),(R (R Z4116 u12 12) u76 76),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1749,(R (R Z4979 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6104,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨(R Z189 u76 76),Z3422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1111 24),Z4508,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5137,Z1924,Z1924⟩,⟨(R Z2651 u56 56),(R Z6290 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z343,Z3668,Z343,Z343⟩,⟨Z1336,(R (R Z4749 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2157,Z5430,Z2157,Z2157⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z550,Z3879,Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R Z4905 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z5841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3292,Z7698,(R u1 Z44 1)⟩,⟨Z968,Z4216,Z968,Z968⟩,⟨(R u103 Z1796 103),(R (R (R Z4998 u12 12) u56 56) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3467,Z262,Z262⟩,⟨Z1161,Z4588,Z1161,Z1161⟩,⟨Z1967,(R Z5231 u56 56),Z1967,Z1967⟩,⟨Z2677,Z6436,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3759,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1370,Z4787,Z1370,Z1370⟩,⟨Z2189,Z5508,Z2189,Z2189⟩,⟨Z2871,Z6636,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4009,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨Z3042,Z6850,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3314,Z7751,(R u1 Z99 1)⟩,⟨(R u24 Z996 24),(R Z4300 u56 56),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1833,(R (R Z5019 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6198,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z288,Z3564,Z288,Z288⟩,⟨(R u24 Z1206 24),Z4667,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5329,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z2757 u56 56),Z6518,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1407,Z4813,Z1407,Z1407⟩,⟨Z2224,(R Z5555 u56 56),Z2224,Z2224⟩,⟨Z2942,Z6666,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4059 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),Z6016,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3092 124),Z6894,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z139,Z3352,(R Z7795 u64 64),Z139⟩,⟨(R u82 Z1031 82),Z4384,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u104 Z1857 104),(R (R Z5046 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2590 49),Z6252,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z321,Z3619,Z321,Z321⟩,⟨(R u93 Z1281 93),(R Z4720 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2075 104),Z5380,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2782,Z6552,Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),Z3849,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u124 Z1443 124),Z4849,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2247,Z5697,Z2247,Z2247⟩,⟨Z2982,(R Z6700 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4960 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6062,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7139,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38893 ok38893)
