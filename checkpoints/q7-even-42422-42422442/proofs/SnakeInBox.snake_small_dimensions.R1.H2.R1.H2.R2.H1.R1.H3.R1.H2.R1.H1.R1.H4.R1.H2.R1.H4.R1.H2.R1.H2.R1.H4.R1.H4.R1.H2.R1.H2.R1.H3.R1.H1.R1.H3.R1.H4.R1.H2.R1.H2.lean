import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s34864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 15637815461) (lf 1144014369366499382) (lf 15637815461) (lf 15637815461)) (node (lf 14295867593) (lf 6715425586424339398702) (lf 14295867593) (lf 14295867593)) (node (lf 7852630117) (lf 1130538756467507222) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3244363) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318524477583) (lf 95668115193886) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1130517868027969592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 1130481580922486792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 1130537662861443182) (lf 16577880243) (lf 16577880243))) (node (node (lf 122606218043535) (lf 1008892084880957468) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056383) (lf 7895981169550786134046) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130493675953225742) (lf 6510321749) (lf 6510321749)) (node (lf 1908921) (lf 7674737344151785357360) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 7181017131) (lf 109956397858883) (lf 7181017131) (lf 7181017131)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 1062939682415673380) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3539287) (lf 112710479093899) (lf 112710479093899)) (node (lf 167129056133164) (lf 112161729380396) (lf 167129056133164) (lf 167129056133164)) (node (lf 14832738445) (lf 9371864829330008408128) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368015970476) (lf 1130531063107223622) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488019) (lf 10603749406) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 14362001486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7969786150348663422988) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351843) (lf 918821190502998046) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 1080976071358775326) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1130533258372415502) (lf 16980353181) (lf 16980353181)) (node (lf 16980549869) (lf 9002983999846767853648) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 131955623100483) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333745223) (lf 9372080992216517935150) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 1130522264866586662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3260771) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717969971) (lf 123156980039726) (lf 7717969971) (lf 7717969971)) (node (lf 12396644407632502292552) (lf 9372081006510169096264) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144046262788374758) (lf 1130533262801600592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3825393673) (lf 13691543628) (lf 3825393673) (lf 3825393673)) (node (lf 35737953558581) (lf 139653010145376) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 698139315498287116) (lf 6510288969) (lf 6510288969)) (node (lf 16577880279) (lf 9076861015148939018260) (lf 16577880279) (lf 16577880279))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 936833944576983060) (lf 1843297) (lf 1843297)) (lf 17114603713))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 139654083887171) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 9298059832039456702516) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 1130517867491098672) (lf 1908937) (lf 1908937))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 112162400469046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 139654083887182) (lf 16309215443) (lf 16309215443)) (node (lf 16175177937) (lf 1062977065811017832) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 16912449603) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 7527091322972686172188) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 972862741059141644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 8707800041680603316260) (lf 16577896681) (lf 16577896681))) (node (node (lf 15503515783) (lf 963869287243235380) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 9298023798844391161900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 792718756635082774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)))) (node (node (node (node (lf 548871) (lf 3326231) (lf 548871) (lf 548871)) (node (lf 12416589961) (lf 954868679756505152) (lf 12416589961) (lf 12416589961)) (node (lf 15369576581) (lf 7379517380278345973806) (lf 15369576581) (lf 15369576581)) (node (lf 1908965) (lf 1130500274499485732) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 10603839518) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 1080981570527608886) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1062950677531951160) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130485978969063432) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 7674512142180183867400) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075615) (lf 1134992876326379548) (lf 15101075615) (lf 15101075615)) (node (lf 1400987) (lf 7379481342685233922078) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 1130500273023090702) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 8781587024572645507120) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 1144024264971190339) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 918829986730311726) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1098968479434702884) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 9298113881832055013440) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438324303) (lf 1130534361642156102) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118208171532423) (lf 11678277678) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 17046683726) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1130522262853320712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 7674584203072756809742) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351717) (lf 131952335372318) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 131951999172638) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1107970730014720014) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 9076870070726705397868) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 1008923975214694486) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852041) (lf 7896026217641687826484) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 1130533259983028262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667109314694) (lf 3211625) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 7896161338824648720460) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 1130537660848177232) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972860937) (lf 639043) (lf 5972860937) (lf 5972860937)) (node (lf 1405158271937331252) (lf 7526983236581629083676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564384981) (lf 738675560435449868) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 7969741119849947774998) (lf 17114783927) (lf 17114783927))) (node (node (lf 30239724199943) (lf 131953073610798) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341855) (lf 810742496161595436) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980517089))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 95667980976156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 1080976072835170356) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 1130531061630828592) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 3277173) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 9372081013107238862932) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175145137) (lf 1099005862830047336) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478164998020038606860) (lf 810737553593761820) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 7822284264148849655836) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1062934733606715404) (lf 2056413) (lf 2056413)) (node (lf 2023641) (lf 8707836070477622345764) (lf 2023641) (lf 2023641))) (node (node (lf 11879637157) (lf 131953475477556) (lf 11879637157) (lf 11879637157)) (node (lf 1441187619047669808) (lf 1080973873275011116) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 131954281570368) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 116561924391044) (lf 7896026214343152943150) (lf 116561924391044) (lf 116561924391044)) (node (lf 2007269) (lf 1130512369127571492) (lf 2007269) (lf 2007269))) (node (node (lf 24740957888523) (lf 3277139) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 16107421726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480331) (lf 1144046258962284598) (lf 15906480331) (lf 15906480331)) (node (lf 132507057627309) (lf 1130537659237564472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 3441023) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 13690847308) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 1130494775062216712) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 7674584199774221926408) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 123158188507292) (lf 810734798842003486) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575925) (lf 9297942726354516951070) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130512367651176462) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 7969930289725995352120) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 963882476215304227) (lf 15771984011) (lf 15771984011)) (node (lf 117661167575174) (lf 9298077843139431333934) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257863) (lf 792724804284579878) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607919) (lf 98967723868206) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465414) (lf 9372081002112122585152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 1130538759688732742) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963857191810515078) (lf 12080144436) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 138552693194836) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1130533257969762312) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 7674521155976508391444) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348927598900822020) (lf 1144003926154002462) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 1135039058096914462) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1130493676355878932) (lf 6376054815) (lf 6376054815)) (lf 9408965512754617893054))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 1144031964036055126) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 9371765743541136310324) (lf 14564270279) (lf 14564270279)) (node (lf 1908967) (lf 1107976778201088038) (lf 1908967) (lf 1908967))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430984) (lf 9371909871923351961676) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107217) (lf 1130531064315183192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261056277933637652) (lf 14362632278) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953526455) (lf 6641602571436743295004) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 792718755963994124) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421719) (lf 9076861016248450646038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10847144907794593103878) (lf 864790095440904244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 1843417) (lf 1071941933398343700) (lf 1843417) (lf 1843417)) (lf 1974465))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 10469621788) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013001) (lf 1135039059573309492) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 109964048269376) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 138001057775643) (lf 14295916693) (lf 14295916693)) (node (lf 7986913395) (lf 1071986464089030764) (lf 7986913395) (lf 7986913395))) (node (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1098963530625744908) (lf 2056415) (lf 2056415)) (node (lf 16577667257) (lf 7969786164642314584102) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416589991) (lf 1144013269854871604) (lf 12416589991) (lf 12416589991)) (node (lf 1581245) (lf 1080976072298299436) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 1130522263792844822) (lf 1990891) (lf 1990891)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230536) (lf 1144019869408149568) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 9371765740242601426990) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 972867689868099620) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797112474035109892) (lf 3359063) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 98967589650476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906513101) (lf 918839882334961728) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 972886377069330459) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984211) (lf 109962102112323) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633258007) (lf 16107798604) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 1130504670667014152) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 7969930263337716285448) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 864777994370547742) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 9297978755151535980574) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1130522263255973902) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 9076861042636729712710) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122437) (lf 3326247) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 16106766403) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 1144009971320078382) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863536651) (lf 3539297) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174817457) (lf 112161863598126) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 9298122893429356281928) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058031) (lf 1130522267685158992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1130537656016338952) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086116386390102) (lf 7674674278363839266836) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15369347237) (lf 900814494413422636) (lf 15369347237) (lf 15369347237)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130500273425743892) (lf 15101321431) (lf 15101321431)) (lf 2089201))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 1144037459110920259) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 7822320306140008218676) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1130504673351368752) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 131955623100494) (lf 5839151123) (lf 5839151123)) (node (lf 16175194289) (lf 1130534362850115672) (lf 16175194289) (lf 16175194289))) (node (node (lf 253979) (lf 1966115) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 7527055294175667142684) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 891797947766325260) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 7674674287159932289060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745419399) (lf 918833285130780707) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 1080963977670213676) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 738675561106538518) (lf 942181) (lf 942181)) (lf 3162371))) (node (node (node (lf 13490004101) (lf 3162439) (lf 13490004101) (lf 13490004101)) (node (lf 34637770711055) (lf 16107405340) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181295691) (lf 900819986267308086) (lf 7181295691) (lf 7181295691)) (node (lf 68726792429613) (lf 1130538758212337712) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 117660629778496) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832803989) (lf 138005219033115) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 1108015258624950299) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 89620667285532) (lf 10671546511) (lf 10671546511)) (node (lf 2056381) (lf 9298113862040845713436) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1130484879860072462) (lf 1728667) (lf 1728667)) (node (lf 16443580633) (lf 7969930279830390702118) (lf 16443580633) (lf 16443580633))) (node (node (lf 15637880999) (lf 1008906383028650038) (lf 15637880999) (lf 15637880999)) (node (lf 1581233) (lf 131952938696748) (lf 1581233) (lf 1581233)) (node (lf 1876069) (lf 1130533258909286422) (lf 1876069) (lf 1876069)) (lf 3457291))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 12416491657) (lf 900825489529700416) (lf 12416491657) (lf 12416491657)) (node (lf 15369609417) (lf 7527082325669036064814) (lf 15369609417) (lf 15369609417)) (node (lf 7315693605) (lf 747687708499165220) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 98966650126366) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 9298077847537477845046) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 972878684984377400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002839869819446395028) (lf 112163608428616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 698139315229851656) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1108016360619688046) (lf 16309182643) (lf 16309182643))) (node (node (lf 8191210140077751713934) (lf 131952335355932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 1080958479172468766) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 747682759824424974) (lf 6510321741) (lf 6510321741)) (node (lf 1777849) (lf 7969930285327948841008) (lf 1777849) (lf 1777849)))) (node (node (node (lf 729663413244969092) (lf 3522847) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7181033515) (lf 131954818441288) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 7896107279136445759534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1130533259848810532) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3277145) (lf 112711552835723) (lf 112711552835723)) (node (lf 167130062790702) (lf 11543363628) (lf 167130062790702) (lf 167130062790702)) (node (lf 15906480269) (lf 131954280874048) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 1062958374113345606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 15033172046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 7969930265536739541004) (lf 16443416757) (lf 16443416757))) (node (node (lf 1368227) (lf 954849988058832926) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 9298077834343338311710) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976408625308) (lf 1071941932995690510) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 9076861048134287851600) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3178801) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1135023665269669972) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 7084369478396991160372) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 92487031301390908245950482) (lf 16107552814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644407632502292552) (lf 131955086180428) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9372026984762366017710) (lf 1071971070926241872) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877321) (lf 13690830915) (lf 5972877321) (lf 5972877321)) (node (lf 3825655861) (lf 16913399932) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 1130484879725854732) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880247) (lf 7674584207470803320854) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229436549) (lf 819750800632234030) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341879) (lf 9371729710346070769708) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130517865612050452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072817))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 1144052854756982908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 9371846808334429126708) (lf 14564335817) (lf 14564335817)) (node (lf 7449976939) (lf 972874286937866288) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 12214452278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1144052852273938510) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 1130533264412213352) (lf 16175177905) (lf 16175177905))) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 7896026204447548293148) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1130522263121756172) (lf 1827037) (lf 1827037)) (node (lf 16577896665) (lf 8781587017975575740452) (lf 16577896665) (lf 16577896665))) (node (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 9371810775139363586092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 1130500273559961622) (lf 1892581) (lf 1892581)) (lf 3293443)))) (node (node (node (node (lf 548883) (lf 3375385) (lf 548883) (lf 548883)) (node (lf 15637881009) (lf 963875884313002048) (lf 15637881009) (lf 15637881009)) (node (lf 15369674957) (lf 7527091332868290822190) (lf 15369674957) (lf 15369674957)) (node (lf 16443613413) (lf 828752501791981604) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 116558836432926) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 9298122883533751631926) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823949) (lf 1130533261190987832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248516) (lf 3359103) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65424767508531) (lf 16107765832) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151174) (lf 738675560167014408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 6124994647185017716744) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15101075613) (lf 1144003926019784732) (lf 15101075613) (lf 15101075613)) (node (lf 2056363) (lf 783713201815928862) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 828747553117241358) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 8707836077074692112432) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 112161125417036) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520135) (lf 7822338317239982850094) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 1130537657895387172) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 3539291) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 16107536428) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806735) (lf 9371900858127027437632) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324271) (lf 1098987171132375110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782210711) (lf 11677491246) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1044920334828765192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 7674638246268285353998) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773132750418740527108) (lf 131951999082526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058205) (lf 1080980469405351966) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1130538755930636302) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 9076897092324469669996) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3326257) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 131955757334595) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266056) (lf 1071947981182058534) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 95668115988618) (lf 3228009) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 1080980472492359756) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 1107999867945271376) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155861) (lf 14228414548) (lf 5973155861) (lf 5973155861)) (node (lf 106115288719541) (lf 1080950782456741916) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 7674674279463350894614) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540203047) (lf 1135002774548742190) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 7822230229749414133804) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1130531059751780372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16980517057))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 9298077846437966217268) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 1062946279485440048) (lf 16040943819) (lf 16040943819))) (node (node (lf 3557007381) (lf 3342709) (lf 3557007381) (lf 3557007381)) (node (lf 134702322573477) (lf 16107618358) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230546) (lf 1135039061855010902) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16174948529) (lf 1130537662458789992) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537312397) (lf 810733699330375708) (lf 10537312397) (lf 10537312397)) (node (lf 516123) (lf 9298023790048298139676) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1130533258238197772) (lf 1810587) (lf 1810587)) (node (lf 2023609) (lf 9076861023945032040484) (lf 2023609) (lf 2023609))) (node (node (lf 12416508069) (lf 1135006073083625524) (lf 12416508069) (lf 12416508069)) (node (lf 1441187618913452080) (lf 9371846803936382615596) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 936833944711200790) (lf 1925351) (lf 1925351)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 1044936280432230564) (lf 131954280783936) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125358017413252) (lf 8264961095818015064110) (lf 125358017413252) (lf 125358017413252)) (node (lf 16443547813) (lf 936838892849070116) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 3293523) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781442908838841073806) (lf 138549069316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980237) (lf 7896107289032050409536) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590605) (lf 1130538758749208632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3473791) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 116561923440716) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 792718755695558664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549875) (lf 7305658325498614562824) (lf 16980549875) (lf 16980549875))) (node (node (lf 123158188507292) (lf 819744752982736926) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 9076770962947600744504) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 131955086876748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457260597382) (lf 9371864819434403758126) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257831) (lf 1130500274633703462) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 100067235512366) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465358) (lf 7896125307828606435400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182190) (lf 972891874627551259) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 963870386419851410) (lf 12215148598) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 139652204838996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 1071941932593037320) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162455) (lf 7969669061156398088212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044026257412) (lf 1144001175226966046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 1144046257351671838) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 747682760227078164) (lf 8523604047) (lf 8523604047)) (lf 2089213))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 1135030262339436640) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 7379562419573154644020) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1130538757541249062) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 1135039061183922252) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107185) (lf 1062968269717995608) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056277933637640) (lf 14362001475) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953526455) (lf 7084324429206577840156) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638600) (lf 1130500272888872972) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421687) (lf 7674593222366639472676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10847144912192639614982) (lf 864790088998453300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 9371756731943835041836) (lf 12819292335) (lf 12819292335)) (node (lf 1843409) (lf 1130534358286712852) (lf 1843409) (lf 1843409)) (lf 1843393))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 1144046258828066868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 1098975076504469552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626131) (lf 3277175) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 112163071557696) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449557) (lf 129752774959212) (lf 16443449557) (lf 16443449557)) (node (lf 7852679219) (lf 1130534364192292972) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 864776894858919964) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 9371864809538799108124) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 2007273) (lf 7969822193439333613606) (lf 2007273) (lf 2007273))) (node (node (lf 11879637129) (lf 864791194952532022) (lf 11879637129) (lf 11879637129)) (node (lf 12953526449) (lf 9298077842039919706156) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 1044936280432214152) (lf 1144019866924638272) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47834058006599) (lf 7527136368864564609070) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1130522264732368932) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 14027432077) (lf 7822338327135587500096) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368016167116) (lf 972886381565771846) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650327047) (lf 10940022812) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 891787497707888648) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 9076861008551869251592) (lf 16980549845) (lf 16980549845))) (node (node (lf 319523) (lf 900809546275553310) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7527136360068471586846) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1044920335231418382) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675216444) (lf 8560262142076933308496) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 138549404860494) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933703852103) (lf 1080980470479093806) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 936839992360697894) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 3162467) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880044) (lf 11677581358) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 9371909869724328706120) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735727) (lf 1044949473161969744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675913) (lf 13422362659) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1107970729612066824) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 9002839851673342902292) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12148056197) (lf 918828887084204067) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 7527055302971760164908) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (lf 2089185))) (node (node (node (lf 4765048839) (lf 3506487) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 138554572562556) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 891809493645049904) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 139650057355316) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 1135023662652096590) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507191877809) (lf 1130537661385048152) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286299) (lf 1966243) (lf 1286299) (lf 1286299)) (node (lf 1515701) (lf 1080959578549895196) (lf 1515701) (lf 1515701)) (node (lf 761883) (lf 1130512367516958732) (lf 761883) (lf 761883)) (node (lf 135805189939383) (lf 7674737337554715590692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15503581351) (lf 918833285130903604) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 7527136367765052981292) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 1130493676490096662) (lf 827459) (lf 827459)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 3227975) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 8265042165009354391606) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 891813891691561016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 123158187999296) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 698134917183275016) (lf 16443416725) (lf 16443416725)) (node (lf 16443662547) (lf 1108015261108060268) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095703) (lf 85767142006812) (lf 12819095703) (lf 12819095703)) (node (lf 1564851) (lf 1135039057962696732) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 698140415144149006) (lf 2056395) (lf 2056395)) (node (lf 16443580601) (lf 8781623047872106397734) (lf 16443580601) (lf 16443580601))) (node (node (lf 15637733513) (lf 1135007172595253302) (lf 15637733513) (lf 15637733513)) (node (lf 581699) (lf 1135001672419491884) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1071941933532561430) (lf 7315726437) (lf 7315726437)) (lf 3195149))))) (node (node (node (node (node (lf 548869) (lf 3424531) (lf 548869) (lf 548869)) (node (lf 15637880997) (lf 900825483422752832) (lf 15637880997) (lf 15637880997)) (node (lf 13758963845) (lf 9297969756748374245422) (lf 13758963845) (lf 13758963845)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 105563719991326) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656552321162) (lf 9371864823832450269238) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127639757) (lf 1130522266074546232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857884217955877012) (lf 13422411848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130484879457419272) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313437) (lf 131951864864796) (lf 12953313437) (lf 12953313437)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130494775464869902) (lf 8389402717) (lf 8389402717)) (node (lf 15638143161) (lf 8560226095687728234544) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 131954817695811) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 1080973873409228846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 1071946881670430756) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062790700) (lf 116559775957036) (lf 167130062790700) (lf 167130062790700)) (node (lf 8707854109071898132620) (lf 1135012667535769664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 1130533262130511942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145171) (lf 11543273516) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 1966158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 972852292208517128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 8707836057283482812428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1400995) (lf 1008893184392585246) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 9371864810638310735902) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130534357884059662) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 9076861052532334362712) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 59926672416805) (lf 1135023662652096579) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140266084) (lf 1130531060959739942) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 783713206178758790) (lf 3342691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010252525640) (lf 1135019264605536332) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1080995317913796782) (lf 1130534362313244752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5973155863) (lf 639011) (lf 5973155863) (lf 5973155863)) (node (lf 4362543159) (lf 17047617662) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509781) (lf 698140415009931276) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783975) (lf 7969732112650693017622) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7379508371979579588652) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 972862741596012564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072801))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 1144052852273938499) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 918833285265195060) (lf 15638077641) (lf 15638077641)) (node (lf 7449960491) (lf 1130522265537675312) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3195253) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 1135039061720793172) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057660081) (lf 1071984265065775208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10478164980977407000588) (lf 17046683715) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007677) (lf 7527136358968959959068) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 1044920335097200652) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 9002947946860493013028) (lf 16577896633) (lf 16577896633))) (node (node (lf 127005875364007) (lf 1008905279020490804) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 7527172396562072010796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130504671606538262) (lf 1925349) (lf 1925349)) (lf 3326211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815433) (lf 1008911880586788928) (lf 15637815433) (lf 15637815433)) (node (lf 14295867525) (lf 819750794927980590) (lf 14295867525) (lf 14295867525)) (node (lf 1941733) (lf 1130504672546062372) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 1071957876786708536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 138551887888456) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 1130493675550572552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 7305586267904576503816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12886196380) (lf 1144000075715338268) (lf 12886196380) (lf 12886196380)) (node (lf 2056347) (lf 7822203200455068467230) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 1130504671069667342) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 8781623053369664536624) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 112155421147203) (lf 11745452171) (lf 11745452171)) (node (lf 127008023044231) (lf 7896125293534955274286) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1107975678689460260) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 138550008840236) (lf 12953460911) (lf 12953460911)) (node (lf 52232104501263) (lf 9371909865326282195008) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438291535) (lf 1130537660177088582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 123159530176596) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7969930266636251168782) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927599370608674) (lf 1134996726899245086) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091061) (lf 9298113863140357341214) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1130485979774369812) (lf 6376054863) (lf 6376054863)) (lf 14093884496544365527102))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 1135024764781297750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 1080963978207084596) (lf 57730333745161) (lf 57730333745161)) (node (lf 197919140249672) (lf 1130534359494672422) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95668115988614) (lf 3260777) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 9298113888429124780108) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192107241) (lf 1130538760359821392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155849) (lf 14227767363) (lf 5973155849) (lf 5973155849)) (node (lf 12416639157) (lf 9297870667660967264284) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 747682759690207244) (lf 14564384969) (lf 14564384969)) (node (lf 16577781943) (lf 7969822184643240591382) (lf 16577781943) (lf 16577781943))) (node (node (lf 10846928735012479320070) (lf 1144009973803499566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 1062934734143586324) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 16980385985))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 105563585773596) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 9371864822732938641460) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1130533260654116912) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704491029) (lf 3162487) (lf 5704491029) (lf 5704491029)) (node (lf 134702322573461) (lf 138550679928886) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200349672429731860) (lf 1144052859924365436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8892402629997261095088) (lf 1108013062084804712) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684861589) (lf 819744752848519196) (lf 12684861589) (lf 12684861589)) (node (lf 1007679) (lf 9371810766343270563868) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1071941932861472780) (lf 1827027) (lf 1827027)) (node (lf 16577798361) (lf 6789194543922755797030) (lf 16577798361) (lf 16577798361))) (node (node (lf 11208532105) (lf 1135006070465912884) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 918828887218683948) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 1044931881714614408) (lf 1135012670153392192) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125358554284164) (lf 1080963977804431406) (lf 125358554284164) (lf 125358554284164)) (node (lf 1876133) (lf 936838890701586468) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 139648580960286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 1080973874617188416) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 936857584546742342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838921751) (lf 3506559) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1130500272620437512) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662549) (lf 7674638242969750470664) (lf 16443662549) (lf 16443662549))) (node (node (lf 15033958558) (lf 819741998096760862) (lf 15033958558) (lf 15033958558)) (node (lf 4362575901) (lf 7527091324072197799966) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130517865209397262) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 9076861034940148318264) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 131955086164035) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 963865983540903982) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 105564793733166) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644899552838074382) (lf 131954817744968) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503516619794991923246) (lf 972891879123910736) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 963870385950048390) (lf 12214362166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130534357481406472) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975162423) (lf 9002686729286012026900) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12148121765) (lf 810742495423397932) (lf 12148121765) (lf 12148121765)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 1130494775867523092) (lf 6375989279) (lf 6375989279)) (lf 17114833137))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 1135030259721961539) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 7527136372163099492404) (lf 13490512009) (lf 13490512009)) (node (lf 15638241481) (lf 828759092217905179) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 123157382692916) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1144046260438679628) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1130533263338471512) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 7527046286976412385308) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 828747552983023628) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 7674638258362913259556) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120685952352403462) (lf 900818886352863267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (lf 16175079617))) (node (node (node (lf 1188989884648439812) (lf 3522881) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049810471) (lf 117658213859356) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1130537658700693552) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 3342711) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 12885540928) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368533) (lf 138004682096667) (lf 14564368533) (lf 14564368533)) (node (lf 7986896979) (lf 1099008061853302892) (lf 7986896979) (lf 7986896979))) (node (node (lf 10551960982613777399830) (lf 900809546141335580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 131951864954908) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1107970729880502284) (lf 1728715) (lf 1728715)) (node (lf 2007257) (lf 8560118003799113007142) (lf 2007257) (lf 2007257))) (node (node (lf 15637815463) (lf 864791188510081078) (lf 15637815463) (lf 15637815463)) (node (lf 12953526449) (lf 9371864818334892130348) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819)) (lf 3293449)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 918844280247222339) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 8265006131814288850990) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274567) (lf 1044925283906158628) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3424599) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 1080976073640476736) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167084) (lf 1130522267014070342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 10469531676) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161703) (lf 139651667968076) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 891797947497889800) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549813) (lf 7674584201973245181964) (lf 16980549813) (lf 16980549813))) (node (node (lf 352291) (lf 900806791725080606) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 1080973872335487006) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130531059349127182) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 8707836094666878156880) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 138546787237955) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 1135039059170656302) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1130517866820010022) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 3195235) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 116559910174766) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 1135039060915486792) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 1130531063778312272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393685) (lf 13423108168) (lf 3825393685) (lf 3825393685)) (node (lf 9076653868811560468630) (lf 16107962464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1130538755527983112) (lf 6510288981) (lf 6510288981)) (node (lf 13798700558169410289718) (lf 7969930269934786052116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15369412773) (lf 94568939372588) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 783720898397323308) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111)) (lf 2089153))) (node (node (node (lf 9597689991) (lf 3277113) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 138554572243011) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 8265042163909842763828) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974505) (lf 1130512369932877872) (lf 1974505) (lf 1974505))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 131955757334606) (lf 14430150867) (lf 14430150867)) (node (lf 16175177961) (lf 1108004265991782488) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302683) (lf 1966147) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 9371729701549977747484) (lf 1581241) (lf 1581241)) (node (lf 778323) (lf 936833944040112140) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 7969930278730879074340) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282290311) (lf 98961281417251) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 864785691690139692) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843)) (lf 3195139))) (node (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 139648446742556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99740291179273090748661770) (lf 1080973873946099766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 1130512370469748792) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 16107700288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 1130480481410842632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 1108015258960576620) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 954852741669879836) (lf 14966579351) (lf 14966579351)) (node (lf 1564843) (lf 1144046257217454108) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1130485979371716622) (lf 1663131) (lf 1663131)) (node (lf 16443449529) (lf 9076861025044543668262) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416589989) (lf 1135007169977540662) (lf 12416589989) (lf 12416589989)) (node (lf 614467) (lf 9298113870836938735660) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130534358420930582) (lf 7852597349) (lf 7852597349)) (lf 3244301))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 90119) (lf 90119)) (node (lf 15637717129) (lf 954868685058244672) (lf 15637717129) (lf 15637717129)) (node (lf 14295834757) (lf 7084369475098456277038) (lf 14295834757) (lf 14295834757)) (node (lf 15906709733) (lf 792723704772952100) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 131953609785398) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3506557) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 116561655005256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 698140414741495816) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 15100797085) (lf 1134996726765027356) (lf 15100797085) (lf 15100797085)) (node (lf 2056371) (lf 6715398556030482104350) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 792718756098211854) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 8707800048277673082928) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1130534359360454692) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 117659287601196) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 1144019866924728384) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1071965573368102982) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 11677319203) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 16912449614) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 972862740790706184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 9076861010750892507148) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1466531) (lf 131951998820382) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 963857187447881758) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1098963530759962638) (lf 6510338127) (lf 6510338127)) (node (lf 69826975227967) (lf 9076861061328427384936) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 1144030864524427348) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333810761) (lf 7527091336166825705524) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 1062940781927301158) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86871016292486) (lf 3178857) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060552) (lf 1144026463994495052) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144046262788374702) (lf 1098992668690514000) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825377289) (lf 1335374) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764553) (lf 1130485979237498892) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783959) (lf 7305658333195195957270) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 900815587817930787) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 1130522263658627092) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072769))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 94568469331996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 7896125296833490157620) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 1044931880975925296) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329107) (lf 3228021) (lf 1946329107) (lf 1946329107)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 1144046260975550548) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 1130534363923857512) (lf 16175145169) (lf 16175145169))) (node (node (lf 10478164998020038606868) (lf 711654507528044572) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 864776895597117468) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130531059214909452) (lf 1810635) (lf 1810635)) (node (lf 2023657) (lf 9076734923155465437220) (lf 2023657) (lf 2023657))) (node (node (lf 8486322024707295297670) (lf 131953476263988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702576) (lf 900814488709169196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 891797948437413910) (lf 1990885) (lf 1990885)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1106053) (lf 1106053)) (node (lf 15637880969) (lf 1008911876090257472) (lf 15637880969) (lf 15637880969)) (node (lf 125358554317000) (lf 7822239238048180518958) (lf 125358554317000) (lf 125358554317000)) (node (lf 15906676901) (lf 891802896575283236) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 123155906297886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432139) (lf 1135039059707527222) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091565) (lf 1130534360702631992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563219) (lf 3408255) (lf 2080563219) (lf 2080563219)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 747682759421771784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 7674521149379438624776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033680028) (lf 774708756708950046) (lf 15033680028) (lf 15033680028)) (node (lf 9224227824150015983770) (lf 1080959578684112926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 891797947900542990) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 9076861030542101807152) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 126458200129735) (lf 1080976072432517166) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577798375) (lf 1130538757407031332) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174686383) (lf 139649520484396) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 1144046259633373248) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291503) (lf 1107994370387132486) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 819742003734659206) (lf 12080930868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 16107864148) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1062934733338279944) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 9076861011850404134926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10773348923200854310916) (lf 1134993975838007326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 1080981568916996126) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 738675560972320788) (lf 8523604055) (lf 8523604055)) (lf 17114783983))) (node (node (node (lf 4764803079) (lf 3326259) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 1135024762163740739) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 9297978767246163886132) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 1130537658029604902) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 12080234548) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430988) (lf 9298122895628379537484) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194349) (lf 1044953871208480856) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261056275651919880) (lf 14362001443) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 1130494775330652172) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 9002983967960930648086) (lf 16577650871) (lf 16577650871))) (node (node (lf 10847144912193109418018) (lf 819754099167117364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 1080962878158569516) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 1130533258775068692) (lf 15101272273) (lf 15101272273)) (lf 1974497))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 109961632350236) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 1080981570393391156) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 1071953478740197424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704687637) (lf 3211639) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 137997836312584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 1130538761970434152) (lf 1990771) (lf 1990771))) (node (node (lf 14832345229) (lf 819740898585133084) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 7896125283639350624284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 7674638259462424887334) (lf 16577798329) (lf 16577798329))) (node (node (lf 15637733541) (lf 1144013272338382900) (lf 15637733541) (lf 15637733541)) (node (lf 1581247) (lf 7896125292435443646508) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 972862741730230294) (lf 1892515) (lf 1892515)) (lf 3178761)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 1135012667535679552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125358554316932) (lf 9297978763947629002798) (lf 125358554316932) (lf 125358554316932)) (node (lf 1892455) (lf 1130517866685792292) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715618958) (lf 95669054717996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832771277) (lf 9371846814931498893376) (lf 14832771277) (lf 14832771277)) (node (lf 130307497500845) (lf 1130517868967493702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258023) (lf 123158993305676) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 828747552714588168) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 7674674271766769500168) (lf 16443662517) (lf 16443662517))) (node (node (lf 15033958556) (lf 864780749256523806) (lf 15033958556) (lf 15033958556)) (node (lf 8389140541) (lf 1080963976730689566) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 972862741193359374) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 7969930297422576746566) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1144026466477916236) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200121478) (lf 1135002771931119662) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911047) (lf 891803996086911014) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 3514795) (lf 25840603750411) (lf 25840603750411)) (node (lf 132504104607917) (lf 109962840309806) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 8265105225299742343240) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 972891876976427088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851398) (lf 12886237248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 16107880534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 1098963530357309448) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 7674584206371291693076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611185285) (lf 864785690750451747) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 792718756500865044) (lf 8523603999) (lf 8523603999)) (lf 17114833089))) (node (node (node (lf 2617434119) (lf 3408183) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 1144037461594194016) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013063) (lf 1080969475765305396) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908965) (lf 828759098861748272) (lf 1908965) (lf 1908965))) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 16107601972) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 16175194321) (lf 1071975468972752984) (lf 16175194321) (lf 16175194321))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 12953526453) (lf 7379481341585722294300) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 7969786163542802956324) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282355879) (lf 900818886352986164) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 7527091331768779194412) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 1130538756333289492) (lf 876645) (lf 876645)) (lf 1144052859925168320))) (node (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810447) (lf 123155772080156) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231115) (lf 7527136373262611120182) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429645) (lf 1107982275759226928) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 138005084799003) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896947) (lf 1130537662727225452) (lf 7986896947) (lf 7986896947))) (node (node (lf 10551960982613777399822) (lf 918823944650850332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 1080980469271134236) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1130538755796418572) (lf 2056403) (lf 2056403)) (node (lf 2007225) (lf 7674737338654227218470) (lf 2007225) (lf 2007225))) (node (node (lf 12416508041) (lf 954863182198366262) (lf 12416508041) (lf 12416508041)) (node (lf 1581241) (lf 963864884029276204) (lf 1581241) (lf 1581241)) (node (lf 1089999768121016482) (lf 1062934734277804054) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326217)))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 109962102161480) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768226848834) (lf 1080969475362652206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 1130531060825522212) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3490135) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381430828) (lf 109962706092076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906611405) (lf 9298077853035035983936) (lf 15906611405) (lf 15906611405)) (node (lf 8855504637150434525356) (lf 1044943975603830854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279781031942) (lf 10940039198) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 14227767374) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 7969732107153134878732) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 918823944785068062) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 7896125284738862252062) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1062934733740933134) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 8781623070961850581072) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1155205) (lf 3457325) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 1008922875703066708) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 1144046258425413678) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 972868789379727398) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105863866925062) (lf 3228003) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3691405331) (lf 117659421818926) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 1144046260170244168) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 1062963871671484496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972877333) (lf 13422362691) (lf 5972877333) (lf 5972877333)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 698136016963354636) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 9002983966861419020308) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 131952939393068) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 7895990184446622285868) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1130512368053829652) (lf 17114587295) (lf 17114587295)) (lf 17114734785))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 139654084190334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 1080973873811882036) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 936845489918836784) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 138554572243022) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 1130538760896692312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 16912769148) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 7527082315773431414812) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1130517865075179532) (lf 778315) (lf 778315)) (node (lf 2023669) (lf 8560226089090658467876) (lf 2023669) (lf 2023669))) (node (node (lf 15503646887) (lf 954862082686738484) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 1130494776001740822) (lf 942147) (lf 942147)) (lf 3219847))) (node (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 94568603549726) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 9371846809433940754486) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 936849887965347896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1130538762238869612) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 963856087936163868) (lf 12819095695) (lf 12819095695)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1908953) (lf 9076626843361478115376) (lf 1908953) (lf 1908953))) (node (node (lf 11879620745) (lf 1144014371850010678) (lf 11879620745) (lf 11879620745)) (node (lf 680003) (lf 1135039059036438572) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p34864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20728a3c22f071d45160cd8629063e074a8a0c0432281450e0cd862b03a545062348414a27f09b40e8513d84d6033a89dc87d2246074289cc14d1eb144de0b5803b210144d61fd86270a06108a7bbcf771ea63d0c7ad8f59061e440441c886911ea1da47b385090de21cf2886d10d107144ce0078611226313cc20a512f82d6003c00c912d89ea040a12cc25904a20e3a895c1491e6d44a608a8422a24f01b4892c1411e85448e4568836a24317ec324511f8c6a1d742f886caa23b192488dd091118d446613781d0a1333ca42b6c179026514ae22a90988a5314a42b6852aa22f01bc804511589ba149a889c6f90c2217da888c61109e6426a887c31f2201443643488d10c89442e01580271e39442631385090845441e01d801d010a431c1c75105915a1fd219dc63b00c610d219cc33906f60cea881c05100fe0032841c199210544060cd90f2a1ff066c18881d32156192a87ec6c50f721b2a87dc19b04da074405e90f99066200e4788802a1ef145c21a50f58026003c09750f38c3e015c0e9430780d210ca07fc1bb01fe0c0e1838373060543c62de852691df178439c88bd11f623ba09bc39707220e4c5e84133826e006409950ef877616ac83b46a581b60402350c6a50bca1a8241fc8e1107d43b630e8648a1d718540e244f189e215fa874c615038a03cc07e80230142105a873c3d30665439606d8130a1c721a44684f778c3a187c7bb41af833200bc12581aea1c3036c08350df81fa0c0286ec0830189436e04180b0a1b3068c0f3c63d03cd41ce1e69072a1af0324114808304cd219e1b7887710cd435619190d39222216647b8858a1a31e447f050cf810602ba866c16102b602ba865c8fb11c9432604180c6a18f0b9c08050c5834a08a401150a7809e429a861c31103a5430613586c4a17f006c2fb50bd8c5642ee1fd8420a1730fec02d842291d3237447450b7858a0e3a85ac3770712097a859c1a30c7217da858c6c70fdd42be1368aba904f01d441388fb0fe1211e4788846a15b191c0e890ab8d8e231a854c8f910852236848888ca14f0fec21090a580ea21e447c87eea147112c21e8d1ea143089c147509f9d220b646ea509d89d6240c44bc8f7112d426e23590998072105237fc5f70f261bfc2bf41b3833200bc2ff81b2a12f0dbc435890d10bd23fe1dc83e28fcf23fc3f390959162171a3ccc5850f31424e1fd841ea12323e443c508f833206ba846c05f00f5422e14786c48df71e4c37d50898ffa20a2843c6c5210b089c1c746fb8df615fa841c2d90bfe00c40d8508181b6040a83bd0770b8d41fe0ac83c1022205d283ec159078a02ec0bb504587724112392c7250e3217da83dc3a10cf61e7283cc5c920ef0f9c83ac8b5116e21ca839c22705520a5229dc5810a76170a838c78f0b321c6c3d1506f8a1e41b63f4881e8217055c2e384e902cd04160828013021541ae02184108fbf00343ef87dca0d319ac242506180da4182833c5c90f5a41967db88aea0c723dc40650618a4218ec21b505f87b61ec282ec609081d416e30c864aa0b317fc0d750578db6033282ac5150869414e39e85d90c9141460bc8131003a031a2cac1950b2a0632827c2cd071d41363918786a09718c421a5049858a0cd281fc179207e0312823c043020d41161cb83e6a087010c820c4fb020d40fe00e8130a07b23e4463503b8ba2065280ac15b202940e606d81348f631e443d8485d91ba217281bc1a1008a008a81ac4dd0afd40ce229901ca063183424f8416a05f40b432448d991f223626d1cda51b4615fa816d023119140ae2278432a05318540228412a04f05e40979025803a0312811c8fb104d40860bc80caa03f145c22b843088b3116480ec6310865406e28b84570869406606d804105f6041a489c179122502360b0808ca02f237445150158afe0de40b850138c7e0a42808c2eb0c261bf43954fff836e008a40dcfff1035403e35382948f331e2c3cc4913818e0074097488b9226222a806c6670d81402e3c881e70c7218f43d850098c7e10ca803c1a303cd401606f812ea007036c0975001844e0a9c14a4fff921a22ba7fec0fb01ea008a7fdc89f0b913fe60d1863f03cd1ff647887fc9113243444448d791e2235a7fbc8af1133243444c4ff5902622c244fcfbf1161227645b889e8fd31fa444e485b913e22dc42d4ff3874e3f7a429c85311ee20527f8c15d02c2031a7f7c6670d393fb642988f712053fae11382909fd317b42f886c09fcf178c2f286c09fcb0fac4834fe3811e19c47ef4fe1834a069c1c74fdf844e09927eec78f07621a643d148758f1621d27edcfc507c93f6643688139202204a7ebc1b51fab0ea412f4851920221427e9c93d00453f4626b850e9f9f039438384fc9f9b01b42194fcb858a3f2611383a9071d3f1e0ab859102cd3f167df886c91772c1405d8a8690eb16443cd46c98c221052363c8f9105d033636385eb0d91032e065801701991fb63f688748fb71f6c45d85e092272384489484191c221027e1c0db00453f0626e84fc9f7f240447f4fbd90d63eee486881a9f732454410c8b710413ede486890a9f6b023c1324fb38752098240bc3e70fd7242c486886a87d71fac40b43e987d60d7c1f44fb182ae161c1ca81668b9b05642d583bb02e9172e2e685550b953ebe1a283b707d13eb633783890afd) (ReplayFast.packedGroup 6 0x40e47a98309033601340e9883910d2234417a512ba18e200412c8f670c3645a489c91071eba3c443218f5b08e6013c89a887d115a0d5446790390c92449c00785f9237e3d92863cf11220e44ac7ae4259a2d244e41778f551e22385c709832922de3cdc06d90390266005c007804700da05ec7ad91d5238e05ac8638259015945be8838f5d02923c428b4cf4322bf441c7ae81431e21453e1fd91d2a273441c89c8f5c8df71bec2bf80e109c944c60b584f987f2065a278c4f909e1441e1778f551e2220048b4913109fe145428b8f671e86012c0a08f59229e441c8af514f863e457a829c61b20a544c61778f551e22453c898804d22bf07c47a95131a29e45a4788880123b63d0c898916f1ece186c8af8f3723a300a403a515f80da200481c8309064e3d4c0cd91d103a544c68b491db1e8601b440087f70fea457c43488ad1ea6234441b819b0c3e074c18481350026192422885f90bfa44c47b251dba29e20048af8f530c3e45bc7b3910f23a320e443488d123a219228b7c771229d457e8ef914f9e223d648a78047009601248b78f42a29f20047ac91db1ece186c8b4914f23c218fc7a990c3107221a446886490bfa457a8f0d16900da47828edd1690c763c440a091db1e85478e31f91e188a210d28eec63f0869476e22891baa3b3066c0e951918336187c8c851d18bfa476a8b4cf5b23b23d0c8b48f11009e471c03a802923a23cda8b4cf5b22d220043fb886911a247728efc2ef03e23d528ecd1d91ece3d6c8b48f11009e0fec400910910fa22b446791dda24e476e3be8f64a3b33d6c3b89168a277066c8d0827b22754756400861d1ebd45a67ac8f11009e453c8b488690fee051c79b91c723a313d489b51c7a21601d28b4d1c71001079e03581a30662079a883c61f0336074c41c886920a7234447a90529ebf1fdc43488d10c950bbe8e88f111ebe475427f91691eb62004226829b0c86385c7098215034601bc0a18f43064e3fe413581491e6e036c801817302f605e4794804923b201d4012910b004605ac88382ef0d4947663f788f90ffe02f403e91d78086008a8b4c801089a0fec30e804f084621f443c88ad11f2233c3f7912722d23d92821c16b02010bd632485fd1eca0bd48215139a2723c428eac8011e223d7c14d864323a2085489581431e8601ac1939038a3a7141421151d19e2244e47af5119833644627afcf5f1eb9473e0368434a39b114421951cb8c3e44fa8e4c0870afd471e468912722bf1dd47b251278bfa43b2871c6670f5e1b027e6c6690afd3d7e400829b0c861e0c10d48db8fee438c3234801a2be200421c8f5f0c623f348938f5f0ef63d943b78f670de2236c31487851eba066c02b8507063e1cf447988dd106a074a8e2c7f5054222b4424445d80da11727e6cfcd1e8546ee03685210869236e7af915f0c62200421c91bb1ea522f633186b50bc2236c47d88bca387165c27e5127a2be3d7c31888010872449c8e0c063086546fe27d8414a37b10e421951279eb23c448af9127237945360268629229946f68af8801087240747af51bb80de10ca833c5a920cd46e61ef818c91ab23ec46a515f9eb620047af915f0f0a46e28afcf5b237620047ae8f5f08863c447ac81fb1ea6016c31591bd1ece140c18890c3107221a447a873d0de2457a8dec7671ebd46ee3bf8f5ea3733d74221820f1e2146de47c87fea36b01fc05e51b3a1520a828d8c0cf04d60a828cac19b2329237e41c886911bd4506304914091d720e4388886911d545e602d9178a35f467479b51ad807201ea8aec1471e6d450627a914090bf243442f836ea29f3d0c892cf5902823c42400cf5f229e200403680631e863c44892878522b944960318f1100da44928d5c6570bed46a627a909aa34f0ea4182513f833644fa8d2c0ab0205466e282919a901321a440451a38c0e199c366869ea343188c25790baa3370fec315919b233f0c3c8a1519d806a01ea8c5c66100f5459e03d8035027a3cda8a7d14f1e223d7c400863108c210ca8a6d0c30de21cf48b38838a2071d3c19c4801a29e3c447af87811eb607ec7a98f590efe3d748a687e580b6462a3eec74f0a510756315805b03360fec03f826d22061f943f187dd10d222b447d887f106e200421181d5023a02f28cdd123084545e68a190c3061245e47b35199817e200c43d51978aea15bc291519583a20a8c854d0a9105d464e019807aa3230c3c0e9517b807e45ea8c7c3570319463617782e7071d462e89a9123218546260bc9002a187066c86151878cc619fa87bc16b015d1176318845d21ed46160bc80c6a30717bc011518187f60c7c88491432247448c43e517f82f243228bec607007e114c8bdc4a30825128625084930afd45e628c8134a0ab09ac064462f8c5e117482a5125a24a3d628bbc16b007602ba8bac4910afd45ce39f85f6a2e3013c89a516f9e52051c79b916d82f243928b5c6cd22a945a603a814d02860524012910b1eb23d0c79b816b05ea1a928a7d14f1ebd459e43488f4a2cb23ec45e85e0a2c71cf4471916191f223b28afc7731ec9453e3bf8f5d029a453a128c0830191021601d816b010a0944056515d82863d728adc3f9032945660cd804d218718a486151578cce1a7a8aac6670d89454e27f9151861204d28a7c7811eb145363b38f66a2971ebc06651499026)) (q (ReplayFast.packedGroup 6 0x73a3d5c78d0f551ea63c687a88f371e2c3cd442587f610923cec78b0f391eb63c687ac904721dc411481990ee2062443c8b7116921a645b8886901f22dc40742c390d20b0a425c86910951fde43487f689b722b426d47e3915a1f8a43ec8ad10f902064708080910b238444240d991ee0362426c90110991fe648087f891072404441484f921a213a42ac90d10a920ee46e883a8fc323743f0489191ba23ca23ec8f108f9223e478888e8ff723ec3fd47d991f21f622f0c8c50bc1220646185e090cb23042f04863917e17822b0c8ab0ac121864548560909f22942b0484d914e158226dc89309b520ee44884da88fb220423e436f90c60dba402c86506dd1fe6430836e8587213c16147e1909a0b0a112c83b0449036640280d881031fe4040400d8fc200323ecc7d900191f8e3f1800c9ec718ac02d84a921753d8631b842e9ebb01548d04f5b80b6450a7acc44322e13d560d090ea835f180c0d74f5380b642f27a1c5b520f93cde036901e9e5301b480d40e382be038a382c7930e0908ce0d2823282e3056c0b841c583420712337c7950cdd0b460d382d0830705740c147a38f1e1e8a43ac3a310e93c7631d91ba921701bc7fc48078b3a3f72210c49b08250fce1c1837d066909a64038f5b0842016c7a980551e520fcc134805f1216244c60ec12b03ae032a485c3f3100e3d6c21080551e52147c134441f8c3a0fec88e841e91a31374291487985a61a9241cc6f10e21201e1f9845507e609a4400c05f23590cee38d87d683a7187c0cd87f503a509a61f98f43067601844008f59027a3cdc8ce88011eb23d0c0a28f5d07e610e422f887900b23d6a131c26306ea09a2400c3f303ee0cee7a183f310023d4c0cd861f00ae1084031890b100e3d747aa90f3107221a446888f51e3a0cec60e4f1d9e3a10827aac3f300ae1084031831f1ece18ec2198f1d88aa0fca70ac45500f5384e31d8432983b10cc400863b1ece1cf42ec8644900f0fcc02b842100c6200422f882f1ece0c7c880883511ba201c60e91af01a2047c0b983f7207530761f9845f00c613fc218433b86760fca485cf431ea6015c48584391eb20fcc7a980570842018c8b3490b90f23d747a181451eb10cee27f850706763d9a472c16b02020074056487987e610844009139105e3d9c30d887912163d8c4728f531c2e417a485c45f00c623b631b843291cb117c031900890f320041f98421105e3d9c30d845f2272018c7ac889520123d4a417c45f0a2a0cea2d6c6670d3510861f985ad1eba10844178f37029608247ac480d8c3a441c81e90ec884320047ad85ad1eba11044178f3702963d6421088f9118e449c3bb8f64884316b47ae842110023d544068f431eb611040cd861d07f6384a417c3f3084220044068f4300be3d6c30e85ad1eba110406d910711f2231c325480d90023d6c2d68f5d088210840a287ff23023d642fe8f670eca3d922d6c7830b59202e306917a8fff066c30e83fb21da231c47c882f10f244a40e9473b87a63f2a2d6c421038e0fcc7ac85ad087200e439d8f37027a42347a1473b87e644447b28801218e3dda2d6c80108423d6489c8f5b07e642b48768f37118e04f447c8f43105e017c8bc801308d601ea210c3f31ea601842108439235910861f98f530ffe07dc79b8f5908423d740a28f611e8510863b48f671eb60fec79b9099100243b446388f910f244247a1861d084613fc1f9806101b604d418488ed0eea3d94378873b10023d6c30e83fb1e6e426487688c711f221e421184ff07e601847a180db026a075c3d28f4310023d6c30e83fb0842108c2d684ff0a5e0fcc0398e150a3e17440a78f29101620348d0890d11ee3d8c48588b3019a1eb42e587d1077a0f1c60e47ff87e63d4c0fb83f300c23d6c4008f59027a052c7a18f5d227223940f383310a3209ac09990ed02e605e4463846b1e5223e48c987ff236a3c7289cc3f3100217f48888f6491cb3d9c7ac814b1eba20047ad861d07f60fcc3ba85d11eca17f416e91270de2232446388fb11f2239443c87110846139c27f846b0aa544ae4348838a24b0f640ca510783360fec417887903a6454c2114f619eba3d6c06d910710fa22b446788010882187487691272242416c2fc8f651ec23d8c27d8667208e1c5c859510787e6018440084410c3a0fec211913509fe3d9c1988134a18f00d484650ada1320fcc400861d0c92231c47c882f23223d0c02f80db22f142661f985f92351417e1048f54a0a300e4818c05d00f53c4600880c89c2f066c13790ac9c2720bc43c81d303a2108c184826d09fe4262451c5bb20bd225686187f5a156192228fc05f20a10fce1f98f111002096422687831eb90fce788880104b211347ae84451eb610e41f984f5008610542f191251e86145c8e743f39eb2457478842f591620bbe480889484b33c4470b8f53009a200470b8f530c3e384c89c825909fe441c7ae82ef1eaa3c448b78f3722be3d0c28d851f05ea233446788dd115a228c3fa83f3238e44dc0b584e7032e17042a14e17a3be44e2709c25909fe441c7ae8f111002190c7ad847307f61874027842310fa22b4467912702923d9479b90ed0bf2010c8df42f58086200470b8e130c9244842fc85fd1ec23d9427d8417206245d212cc2ef1eaa3c44400913922d209647b3861b218e036c895806d03e2) (ReplayFast.packedGroup 6 0x10f41378f991f52145c7b051cb83aa11c48e58f371f31447688e90baa3eb014c8fb5191805e090c84750f3a32243cc7d351cb80b6017c8f08f8f00f60044012803700663dac7938243211e472c41251ef80ae0c3c8ec5191a3c23e3c8fa8f7d03aa187c8c88f9900c6117c8fc8645118e1b1c8f780571ea241f628b907ca3f307542fe91111f5547be30f81d104de47ba8c8d1f51efa187c0ea805b222211ac7d585fd221a46428fbc07f21d547d60ea846b225147b6030919ca25300e4030807aa1e71dfc0ea4e15858a0f4c19b49138ac6149a0eac0391f4a07544898f9921e638547d3805f231538567b5805f23c23e3c321861d088217fc01c8e151f2a192410988c9118e068c811909121063d0406d807b08ce008c7d1912905a60b6c08384fb1f5544a60d681b10486000479390bb010612a47974e1580be01ec0fb8f7d08823852879c9131f3207547d282071f4e43cc0f68f7ca1e700dc220805f00f6385602d861d00be47847c784671f463d9c3258f2f118e42448a884ff0845244e01c91ed03ab244c7cc806303aa3c9c0198e14a0ab126c7d149139ea24154797805103aa3c9c7d284190a0a14a487989131efa07ec7d381ed0c3a11047b584230bfe44a27b2c8cf21d9244e2828051006647847c7826d0c56244c7d38f6523ca47ce7d186090841244e31584411226108a879d0f308ce3e8a879cf510a0a457c797505583aa3c9c7a88fa521e63dac8f9843920aa3df40fd8fa70bfe11547cc80590a0a18748948422a0ab10e482a84551f31415602b808300ba1414315842310fe44ac82a51f383aa3c9c8f4c05d23254796282843b084543ce10191e883ab3d447d281d51e5e43cc8f251f1806e01ea8f2c05d23c943ce7d284391ea247847c791f11efa05147ca8203041e3dac7d38461805e090c2ff861f205e224a0eacf511f4a01fc87981d502e611847be91f183ee47a2230d1e11f1e23ec315861f1f3211847d341d5a1e610e48f08f8f1ea23e9422a8f990a5214140a28a8d1f2a043c8f881d503ee3df28f8c02f04063daa8f5c10f0fb1479e5848113150d43ce7a88fa523ce47ac0a290f306aa3e528f5cf5120fa3e6422081451f4e083c7ca51e79ea23e94294806323cb01ec01a813f1e8147868f291e723d63d04106820903fe3e9c7ca8f6b0c3e420c81691e0a3cf479c0ff8f6aa3cf47ac7a0843923e208247ca91111f560b748f38f2f00a600c430281b1104a1b1c8c8820d1f4d46468d6919100be3d428f8c43923ce3cbc02991eb1e823e941068fa70882187c7cc8063041207fc7ca8f6b2106209436381d104f647be4768fa8a3d747bc7cc806323d63e9422f919ca3df479c797805523d63e9401a81f31efa47bc8ce820900be08340ff8f951ea23e9c7b588a50bfe20c481191f1087a3e8c36484f51f56104416d849b036200bc79351f1861e074a8f7d1eb08d63e928f5c03523ce3cbc8f58f5100be036c8f68f9900aa01ec21c820d03e607fc7d38f7d1ed617fc40651ed80be38528f5c20923d305147ca51e783fe3dac1068fa70bfe479c1048f9503e63df402e9051087211547cc91e100b6074c463830f239e3d4400e880ca3cf187c8f2c1f31ef947860ff8f6b23bf17fc32451db850a09428a8c6c7239e3d6c00e9150a3ab18ac02d819b07f61b1c84891cf1eb6108c03e81190fb1474e315805b04de129c7d651cf8c56016c8e5c6c720ab41540e851c78d221bb285ec61d087a42ec43d9091111e231c85e51bf851a46ee31c9006a36b008c09080c4a35f0f5419b51a987f2064a8d0c2d30209453e02c914ea33f2324325519b8d9e45528ccc53d165546062e3884d116145ee02a8f5d04e246628bcc0db208d45d61a282a2a2e31f440cb516f845e17da88dd11b21751ad613886b4a2d313ec20b516784e22aea8afc4a9164122362e0819489873d4c44684c2a2631704898515d87ae0e3a8a9c5c1031d45364098fb0a2871414590513b8c6e10da89cc05723213d9e0298f66a253424446390eca247199c889511b911a1312884c0f701c5441e2fe8648a1ff045421150fb89ea105285ec4c50c8e121c85e50f39612045456f400d801a02fa875c26d1c2d43a643e8113084942f62fc8412a15b446c3254c35861e3f2a606c2c701c5193661a811d18190036401800c8c9719342ea864aa1330344016807f0fbd1b2627d86c8a0fb018c218507b928e12f44aa505f8b7e060a82cc481011940fe7078e110afd40f68ec903b8fc620da813c4a91609407e043849320d1406e30e90baa017014c8e54ff98c3e07427eec63708693f2e7a991231eb53eb64898f528ef31834209476d8cae1db43bc8f778e0a17da7b3cf630c563d9613689129c2f02fc87c81d0922721fc89581d0921b0c24099410b8b0e042a480c05d086523ee02990fa91f3187c87f48f7834243a2472c03b11c923ce30f8e16912b187c44a48f18c4644ea470c05b233523760329026918b019481f48c380ca244a460c1a3201522fe3ca8fac916f110489348b58092472a456c311229922ae026913e9153016c8c048a787f64422452c05b233d224e0cc905890ef1e2c83d416782ae059a0bbc15902ed1e7e3c5879e835b06640d641ab833206aa0d8c199036105a60ab816882cb055c0b2417582b205d20e6c19b0399108e1fd842283a3066c0e841cf8336))) (q (q (ReplayFast.packedGroup 6 0x1d43f790910fe20fec8538423095a02e43ef80d101aa034c191885b0a1d47360ea8f1b0006112c2228fa31f3218dc79491faa237446c7d391cd03f23e528e6d11b24263e9a8bfc38f0dfb1bf4168511ba2363e640ea8f1b1e5e012492150fb88a243ea88dc1d51e363cbc8e68fa522fe00ac7b581eb22363e528bfc61d03aa3c6c2228f2f214e12a47d18463246e17e42ff85fd1ed645fc7d5523783aa3c6c2228f2f00923d9603a91051ec947360ea8f1b088a18747978049239a1fbc848914f1ea201ac21184ff248e3e541939039246d491e0ea814d1e35446e0ea8f1b009219b47b580450c2a18742229247090e492420a84631f4612a488d524983aa3c6c27a9210a48f075478d902920d2118c27a8fa31e8212a401490a6a487000c31c806f237a490c2288fa5247e47360ea8f1b00ea00ac0a691cd1ed549162ff9190a0d318540228416810f021c834524380de000c31c8432a48301d491fd105119e192a336c61d088a00ac2ff8510846719b4119523d9ea207540a08f1aa47700ac03a521583aa3c6c21b843323fb15348fe520f8bfe1864817919091b7236c7d4c027009201d27afc1471f29000e7af8fa91ea2075478d8003008e0134024804f1efa3cbc7cc91e31f4a05e490751e38a2e478a907c1d51e3605240a68f411f2a0c9c8014003891e075478d80031e4e47fe01380749f53123c0ea8f1b00063c9c013804b00ea3d7e2478fa9242a3e9c30c8f5ea2ff13cc7b0c04508293cde0258027119e441403a4513804e1864288c8db00e9123e288848f1ea1144690a8fa703aa3c6c2258fa3088a3e642268f371f49123e21c92151f4e075478d844b1f4611147cc844d1f4a3bfc77d813b1e8213d42e7906b0aa6123c24b85130a2215fa042c48f0afd000e90a8fa703aa3c6c0018439089611142268fa31f323e9401f849b247210442f184f51e523d82001d2151f4e02147b585ff1f5218648bf88db000545fe0ea8f1b008e012c0248f5122fe3cba001c00321f3075403a8f1aa1ef050c7d240858006075478d80851e5e012403a80851e5e43dc7cc8fa9242a3e9c30c87ef220a43e446c88cf1f1e191c2eb85f90d6a48e42558fa2810b02147a090f71f3201a486491f983aa3c6c09d920e810b075478d803d21ee3e640d080851e5e01a4041802301b63d44025800300ea1fbc36392151f4e03241358ff902823df48e6c1eb1f29021601e8003239a02147c751cd83aa3c6c0248fa9242a3e9c30c827100ea1fcc8828847119e0a8432382350bfa3d5417d8faa810b3bfc77d825502d6021447282f705d247e41c78f5107da05ec0c650f983aa3c6c02492151f4e3ea43f786c703d23df447bc27b1ff1000e87b8f99242a3e9c7d481d51e3600040128003005600a47b58f410c2a48e48e688f71e5e47fc0f48f7d04f602fc87c8ff8a3ff3ea490a8fa70c32075478d8f8f0dda43ac5858f7d08a207ac8ff48f78c2a48e4041806911ee09543768b2491ef23dc05651cda1ee3e640ea8f1b00563dac30a92391f4600a47a08fa909563cbc0418069019240dc13580db1ea247347d4921520b63e9a8e6c1d51e36000490a8fa7118e1b1c7fc8f7d028618fc8e68fa4a473113c210523582d6036c90fc2f1020143de01f81d51e36013c7d492151f4e186487b8f2f11e23d742578f7d10fa233c8538fa91e5e12bc90a81d51e3600ac90f8f6b164a07a4376521fa42a3e9c0ea8f1b005600a47b58f410c2a126c210841708c613ec7d288b71f5543de04181d51e36013c7d492151f4e186490f80291e8243dc243849b1f46129c88d521f8106075478d921f1f46126c91a90f71f4a48de0a48f40a43f075478d8fa9242a3e9c30c921ea46b118c2e7849b0999447630c84a7223948ce3048465084148c602186c8884300fc210522f83aa3c6c22491411f4948b630491f2a233189488c522b83aa3c6c01582051ed548a68a091fca44b0b6c912521383aa484c78d522780da4072904c625004e4822912c6050361488e8108f50a443188c013921f894e429a90ec47f0cdd486e1628336a43307540a38f1aa3ab00fc8ea521782d602b290ac1d51e361e047ca92138efe47f2908c1471e81483e0bc8f50a41b09ac7d6520b8c4a0134904c27b240f01d4902d0b103a13d867b08f50a3c307548f08f1aa40705247d2520183aa3c6c0fc845d23ff3e548fec14d1f4947ee09d8f50a3c305248f051f983aa3c6c0a0813b1f2a0bc47a051f388a6104a8f0c7851f4947560ea8f1b087210fc8f950f382222b8a7b0c13b1e8107560ea8f6121e63e64031845f232543ce8798f9523aa18748f051d5a1e63e548ea91e1841e3e9a8eacf61006607548798f9523c23e3c8fc91d5002e018402e8f7d1e5e402c41886c72046231c8e58fa308e2080c7b5849b082202c427a82351e8200c444951d59ec200cc03d846b03a93d868798f9503aa47847c78f271ec23d44101820f03ee3dac7d38f7d048600bc30f805711262094363913f1e5e01748fd843908be47547cc51fba1e63e540fb8f7d23c23e3c7b08f5100ae083c7d3861f04063dac793802f0486224c41286c7227e3cbc02e81d104d647de788807aa39710f43234f619e4e43cc7ca81d523c23e3c101820f03ee3dac7d38f7d0bfe090c30f9191104a20a481186c7108e23248058f2f23963e8c32382a10872) (ReplayFast.packedGroup 6 0x3e9c13c81f91efa01d40cc83fb0fe21fbc81186c72122423c7ad90bb0846090411b831b062a046440287df08f6020211ecfab1ed6238400180b9098614047cc8249020a02d43538ef91dfa019481287f10fde408c363908f036206041cc8f8f03ea082c8ed8f7d1f2a3c9c7ad81d105aa08f4186827c8303000c05c84c30a023e6481287ef0d8e41547d28f4100ca3eac2478f6b11c2092408281d51e363bfc77d8fa71e4e020c06781810076182480f911a9f573e947a08f6b098618149188faaa04b123c470824921f13f0e08280b9204a000a7d2c105243247847ca4f6b820a3dac1028f9503aa3c6c9088105040a3e540ea92291e35238600180b9098614047cc810503aa3c6c012802b0052009c9158f6b1e823c9c7ca81a103de450404191d51efa3e944708f5100ca3f0a88dc4f1082943de06d9036a0ab092405c800304d60a347be90418c560742812c28504163e5405c81d51e3605049114fa7904e46427b0c26b0612210627f8f5e898719840824249820a075478d804b009a013c7a88f7d24023e62082c1d51e3609247b58105009a013c7be88411f3104160828f991f4e3d040018637017201a40ea8f1b086e130c7d38f611e8121060f588411f293e9e0ea8f1b020a3e648128f27004e3e9c0018637017201a48de9240a04b09247b58041000602e403485010342075478d80830046036c7a8845121ed216e06e82d0820b075478d9025004a00a40138f411e4e04147d3861d03aa3c6c2229025004a00a47a080271e4e410421188c70d8e216a082c1d51e363e9c222861d020941060ea8f1b1f4e111430e887d119e04161248f6b0c2a3e9c8838104a04b075478d8fa7088a187487c87ef0d8e424442d84229f47019c8df4f5f82f2231603290250271216e27f82491ed602e40ea8f1b118a3d7c7a8885b03d63e540a3916d1e81216e05c8f7d1eb60c24099903910b53d7e0ea8f1b028204547ca8f5b03d63df2462c0b900ce01947be8f51107b04547ad42499f4e17fc41e8f99118a092260ec5ff00561fc43f790230d8e224c0d88ff90732087c36448c5817201947a880671efa075478d8445009e1ffa42dd1f91e8109260ea8f1b1f4e20f47cc84450c3a013c05c885b1e4e3cbc4628f7d0492209436390911eb6108c27f811522a23d42462c1d51e36013c2228f2f1f1e02e400191bf051a07c47ca81411ea230744624f2f8056209c922485b83aa06a405c885b000520f60d480b900060754034883d1e4e216e04191db042a0a34064483d9f4e000c31b80b900d246f40ea8f1b005606a441e829b248a086c10a882d237e4414193807500963d4241ec0030c6e02e403491bd03aa3c6c0158f8f107a20b488288411f2a07c47be804d00e9210605c8069000618dc90a483d800602e47c7863700d246f421b850103aa3c6c1248f7d03e247f47ca42499f4e075478d802b112608f412485ff0362000c05c80b50d4e3be477e861f0fea1b2630f804d1ff2476415e83bf04fb09f442088048a0301a447644c38a2e47ea1b7c17902710afe30a8463084109e691e8f9481b302f408b87de817302e488d8f7d03aa3c6c79780491df23bf406c8f27057e3e948a084f51f4e0dbc7b5802b04e601d421c844b20aa41aa139c5ff0056187c02487f10fde408c3638893036222d47fc91d9057a0e641398279049f217c41e824e86df446c7be80b900860afc7d284f501b23c9c797861520d243ec20a848709363e6421c8fa31ece12a47c7913109850afe06c8f2701720dbc7d392331f4648bc15f436f83aa3c6c22682bf857e036479380b90086075478d8f2f009201d40a1814d00563d447ca92351ed504167d582fb09f6071420b80ab02090afe88d8f7d03aa3c6c79780490fde441436388cf0a023e9c30f844d116a0afc8ec8f8f10b60dbc7ca45018fde424406c8f270172446c7be8f2f03aa3c6c9198fa3245e3d8c7cc84531ebd0afe88288cf22363df40ea8f1b0c3e113432440d98172010c88d8f7d1e5e075478d80d91f4e187c15f86c91f5617f42808fa5089a236a280c0d91f4e02e402182bf0d923eac2fe911b1efa187c0ea8f1b1e5e01fc0138049000613d420a84110bc6179430a84871ed614043f8883100ea0744455844b04d63e3c7d186db0d8914060ea8f1b004e1fec81180990362058c8d042bfa2363df40ea8f1b01b23e9c30f8f2f08723ea43f786c70092476488288cf06de0afc7ca436fa2363df430f80b900860c3c7a8864901b617fc2fe8f6b1f560bec82042bfa2363df40ea8f1b1e5e03647d3861f1f521fbc36388ab1f1e4414467885b0c91036679781d51e36009c05c911b1efa45047d292031f3218ac22180d908ca3e8c25490a681b302e48a08fa503aa3c6c9018f990886446c7be862b07f61824797807f004e010c072819b00923be477e8413090e3ea43f887ef0ff61f7c3639091013602640e88f5b229e108c1cf827304f20afc28080d906dd480e05c845322823e940ea8f1b1ebf407403681431ea102e60ea8f1b1e8202e47af51cd85b206aa05cc0b91e813d867d281d502923c6a05cc1d51e36480c0ea8f1b027602e242dc5ff03fa3daa256c6151ec102e679791e11f4e075478d80290092446c7be91cd00ea1fbc3638ff903360cfc30f852f23b209e405c8f99000618dc7a8806d0a2e10da05cc0290092)) (q (ReplayFast.packedGroup 6 0x58402a805919fe46146834eab9d56340a73dc15b02ba37162e7818e936b00e467d48db82be058481b88db131e00940ad815d2432352430189b51052211c8dc82a4936b48648478d4891b702dc4c78025136a371473d88db1eca3fc46cd4f65809e17ec2228f6491b7013c1fd8247004a01fc46d8045008638746e48199035e3aae41288290fb21ff4073809691b717ec222861d11b539ee75582471d3e40ac4188845054209ac0218dbd2452363c8058e370276051c31c90071bce0c9c73d502b8afa057c2b9856b0af2058481181af206e40fa755c63720553a0e91f8fa89b8b26d4123898f06ee0e24132857d0ad6129492e84891d7601141348199248a20944148847054209ac9148d9300923aaa5e5c4390896140474f49b5848e02dc4c7802506ee0e24132857d02b615ac1c289b5035206643019191104a1dcc5e584a51b8a0fec0278fa7087e3b1c02183051b820b7c5a88bc70126039c3ec4dc58afa15ac2528603232220a43fe88250332091c0128377071209946e284391d063aae012815b1542299c49284890126010c3ec80e71b813a0e00380490136122492c4dc58c064644416910510521ff41238fa71f52001c04d84891b263a542298500979726d43019191105a441405b898f004a05840ae845917963e9c7d4804f009a363c9288e3697971dcc5e584430efe010c6e281470f023a0a5e5c377048e0e24132877f1d5606a41bb856b070a15e474d8043060a36f427e82df09d22f2a92ec24706ee0e24132857d0ad61294550525ba4b63a542248e9aa4b710fc2218eb4a4b3364c2808e94936b057c0b089b5206e01cc92bc781042126d60f789b4a4ab05840ae9251851a033a4dad251136a263a928c1ef03f2382a927c489154136be02280391a1502de1c4837f016e1d4e7f882948ddf0c9c09740b7931e0ddc1c48265247a486405b92510dde342c3a9924f1c051d4e91e92510dde342c4c780250ea6401c6d781f9136a382a929c5ab238126d60a389b49b5f342c10d83271bb204ec4dac0431b5d1d4e30b863f0c66383c70e804f0bf6111428846ef8dde0ddc1c48265131e48f405b86632432180c0d7882911ae19fc24488471ba20a940b0815d0ea6033c6c9475387be056c0ae85d303251bbe9288377071209944c7923d016e48642b585730afa15e445f80251a9233ec301908f104a1b1c3778d4d009a4462377c6631a92180c012908f2046232441292531aca18cc0fc90071aaa35240cc801506ee0e1402186091a820bf42fb82d90dde26d45da87db0c421abc6ba875317a5494e30c8647088a11346ac8d610086478c6a0813b1a89494601c898e9ba309c415040b7a43238946b680250afa15ac0d788290ffa00e40218d331ba249442528ec3091202da928c15f02b605740a3814902763a3476b8dfb0b9e04bc5ddc351032102de2be85730ad615e40b0815d17762dfc04d80b7019e368a927c26f0c4a0134854c2a12152074290cd24f243235a2927c243048e3882926d24d04e209b4725524d8afa15cc2b585791b06492e1378da2a45305840ae80ce931f0ddc1c4826502be05840ae92291cd6354491e8e070496008c0d185ef131e38c491781af1cb62094315805b0d8e074413580cf137a02ec6c3523d82be058481b5229a452057c0b0923d048a091c924d0371a91491e8588074a4870eec1f2523d86ee0e24132815f02c248de4918022a46b3fc4147522982be05849148022a45f10cc915c45508a60852914c377071209940d08e211ad2090c4915223829a358290cc2451a9148567f88d3e8d1702540b446818d021a2c2fb52138b0a3f6c3ce52118b7a1d3c095852690b30edc19083e510b221ba335c7950cd615fa901c587098548060918129004547f62d4878d02ae161c426429785f60a5a8fdc22d052932b62d285a9195947e67fa85c8a3c31844918841523b7029c0b851d58aea15bc29351c182ee206e40d85c6a2af1b448ab44ef89ae14cc2774087810e15fa445c6430f0d0a5e30981c485270a5c1be829290ef160c4458876a343075c19c516d8e5a0cd2898c1d722370fcc14850f98fd61eaa869c29503e20a6282ac4e301c53e967d28902a04b0f242db87ac91c30394470501f8e02216a807c0b5201d3fb62c688769f571c3c2474fa5912e13ba7ccc1e321cd3e5634686830bed3e3e1de87aa9efb0e74387879a862b0c542874f6b8832148a7a8c1b505f93d1e0da82109e830b141804f278ade129278dc60d08293c4e0ee83329e1b3f143ce42d585aa122a785c3231dff434c3d5448f873a123c3cd4efd9f6e1eb277cc3a30b2219c43ce4b75836a0bfa482c4dd0a4923863838300896711dc259489d80ce008a445c907110e170a442c3c90f563ee40bb48698b6611dc24648058d621eb2261c0eb02cd123e7f682e2891b1eb444584b288f70e0c130431b8e6e1eaa18ac89d12290c3631d91c085ab21a44834279920a2214246424984be0906115869a847b010c3bc41d58be21a6a0c0c10d0e5a0cda08cc1d7051d04165fc8cc3012a2dd205cc06d0861020604080b900b6016478540b981023c4c02b8f0c8103012c026804f1e8d000e00180b9020a130c2808f99010218ac7be81f503f23e3c0c0827881033eac2478f6b11c2000c05c84c30a023e641248105016a075478d8ef91dfa08f47a88fc31f1e) (q (ReplayFast.packedGroup 6 0x56c0ae8e2d19f6342c6908243248a111c4148d27108e0a941ef85d1032138b60af8161089a112c2228eb51aba3b0c1348e95048649144148847054209bc71d81a323c6008c6f580431c5304ec6e04bbb809610e408780b7247a2eec22684451c5235846ac8499047a4772714ce190c863ca270cc57d0ae615ac2bc903f1d4e17fc92286191c17408c464864497770ddc1c4923d04be012c21c810f016e0e1467d8d331a16090c9228829108e374467f83071a3a1104693860d24a21264021840f1a0613cc69b830505be1b845e7430787120dfc0b0815d019e404c183404b82be058481b804a93371b1c45a46ef8c1a395a025c99b021e38b43778643016e2eec0138e29009640247058e18a013115c794d009042938a630e804f0cda01d470c9105119e191c2fc85fd1c52118c24c8dd989e6103a5ddcd6122f62eec794499b821e38b4377899b004e376491e804b0c3a19b4853826909520c9e7f88d7e8097190c2be85730ad615e481f8f2f241e0134024804b1d4e38dc6c78de7237e0c9c10d4dd99c5a043c377899b02be05846ec91571c173cbc907804d00923b5c71f92551b2d376608786ef1c5a266c0ad815d230a48f42e8925f032237641fb81411c15467e04887d8a30b090c9228f2f105201240258847054209ac92f92291af5266e6b09185245635242ff802b233e441446786470c32186c2288d6d133614547ee519f80ea012c8cf522ba30a057c0b081a1004601048eecd410276467e92f8d44a30b057c0b0903722f735246ac866d809e19b28abd0371c313ca67f88457021e0e241bb837f070a0a5455b924d0c7e401c8ee8f290a2a0cdc0f5835104be2bc414e8a9e91e7016c479505380fe12bc8bd503d8d9e18d48714e2d99f6043c05b838902be0ddc0b0903704be342c121920f1a66199c367860d02be058434f8be9137e101401146ef821e057c0b086ef19f640dc7168d0a8ddf043c0af815b02c240dc3778d490bfe00ac32588c9204606c41698143029235146a086a580861a92377ce2d02c2057c81b923f0ddd395e24c91568ddf009c0af815d00ea05340a1804d1c1637643778e029c5b4914811919e933735d47168f2f241e01340248f031ca249546d4497592ea18e431a8e5092eb3c0c31e8e4a88db013c21141398cce42ca087d185021e395c2368139021e1ffc48cc1a10346084a3ffc03902be0584011410fa30a04e473380b702be05740878131025e0c2419383291c621ffc92e926503a6013492c47ff9cee187c27f815f02c2057493480230342381c2ff81d320a6014c8958d87227a073a087c15f02c248ac0878023034638c2087cde100ae04e4733861f016e461491592691aa20e240af837702c240dc011825f1c0e00bc2ff810f0286344c22a87ff1cb5043e02b819b02b6057448c89751372266c048810f022240f2934c439088e499e72f92638c1a493a915d22b2309497622692598072344a915cde1245600d409f8db6a45737840a18d12a30b04e4733922b24b2398c05b838906ee497401c8d130896111472f8e5b008a010c24c825f1b6e46142f586e10d3d497e0af815d0a2e04c292ed22b007204e4733922b24ca00947318d1324ba01d492f92631cad49962ff80451c0d498e93187711ced498e88288cf24c3186c324525f8fe2408c02280431c0e420c6db525d809e01340258e5b1c62478c6f052598c1a02da915d22b1cc549463068463249f1264209522b827205840af80230342068c0ad815d04261dee2e883f7032104e60af81610ef604e4011446d829a344a09cd24f1aa20684703802f03461dec05b9251087248ac2368e5b1a26013c09c87ef00e949460d18e310342381c1bb838904be17cc303837f070a1b7434e84150e3639cc3c087671cae0cd417f8e7705b60c444e74139834638c402d862b02be05743639091229e108c6f084ff02720c247ad518382be05848c1473f8e7e1dcc382524f8efe398a90cc5eb0d451dee3bf877a931f199c3b6482d8e3613f205bc98f016e39ac6a8877b008a381c12580431b6e00e46898025035e20a441687fd220a1dfc73392191cbe1224225809b000e01d290cce671c0e06bc41691051a2648648c28e5b009e111403a51859e52461290cce671c0e06bc81188c90c06185c3225185827637823bdc0391a26010c6db81491cc502de4c780b70ef540ae73d8ed29d573fc46cf4daf9cf63afa5ddc45711d926d60a38e888ef700940228039008648647108d2f1b9a1dec0a48ed3027637dc4da8ee111262094363815f02ba051c87a81311d120c2428b83271d463d6c72349b5804a04ec6fb815b02ba1174751804f00ea10fc0a38ebf21ea3a242e78bba8ef71dec6b448db82923b4a3bdc7f12046423c92291cd0c0a3b84744877b1de902de4c780391d56263c05b88db136a349c81588ed1a3a46146d78603008606bc81188c9249e34ac30e84410c8d493e243856b0af241743b984fca30b236c4c789b5048e00946d781af10521ff48178ff119fd40be03f809aa057263c46d89b5205610e46d7860308ca113c6958d1d0c3a40bc0d7502b848e0ddc1c482650afa15ac8154eab86ee0e24132898f11b626d4123857d0ad600e4755902b894a493c6904eab931e02dc46d8039136a091c0128daf0332010c0d7846311da34741fd902b1fe233fc03f8eaaa057) (ReplayFast.packedGroup 6 0x2e040358d0703ba2efc5c086d51a4e0fec67d807f0096003c1c48377070a07e40f5861524a2118c20a913304ca13d418081c483f3012c0358d0719f6344c023800f1a1607e46818bf782be056c89641f9805e090c0cc80d10fb2209492291cd1a5607e468b4bbf9a4212a48798a8897031b5469380b51a260e241bf8d0f051e09b40ad815d031e173c690871989522aea36ac52f0832012c2b985790daa343c0358d070a4a141438c915f1a411c6602586d51a1e01ac68385050a5e15cc2bc84190a4a33ec689838906ee05745df826b04e234cc38c82651a5e091c5c080bb17ed1c6631c8718977f1b546878bbf03b2012a5dfc04b00d6341c282852f0ae615e420c8525157d1b5605a804b038e0dfc1c4828f1a2609b43158cfb00fe011c89f90eb106e1b1c25484af10fa231c6908d33177e44d469d86d51a5622dc3af8d368dab1b548a54bbf8a5e106467d8d1307120ddc2b985790882106c69586d50c5a03348aa82651a5e091c5df87470a4536f66a2815b02ba050c6e28d609607057c0ad80291a92487c6a04a9f82ba21260e8875384d6032a25cc8bb156d043e306803908ce493a025c04b021e068c3ff440588aa1402193c57d0ae615ac2bc8d59048640fa183cd9b04da390a087cff10096043c05b837f07120a3c0af81610072460c01185f31252493411ec6cf0d8904162548d7e819f2c0c5378095153d024e1218a968097043c1c4837f02c20574049823d020a3a541938ec300960a4471d80cf04de364c2578aba8097024c0828d21047a043c025875302be05840d181f923ae0c1a193c0b70cce043c0258093047a1d4c366862d0d8a0e241bf9235016e043c0258093047a1d4c152c38906ee0a940f7825e854b1b343338607054a1a720d5c62b214d04161938dd1214a041425c810f0126121c025823d0ea602dc2be838902be0ddc2b9837f0ad615e40b0815d206e097c8d19013221640fc7538243080a12ac42288491b1e1fec8119105019e06ac03a8291000e068c04b802301d6010c6de510b8afa15cc2b5857902c2057402784a7095238946d18243019e01d413591c4a027404c6ac50a582be058481b8d48820b374411e81051ab210fc0878093016e012c3a990a70c2e188c3138d6d1aea1b348714105821e024c1938487009608f43a980b70712057c1bb815b02c240dc12f86dd020937461938487021e012c049823d0ea602dc1c4815f06ee058467d8d1d206e097c68591a3048634cc25386dd17f10c9e0af8161064e374481b8d0a81371fec04d4dd1864e0ddc1c481a904be33ec0878243047a34746e88d33094e2a8a6e8c377071206a412f810f016e012c049823d0ea6181c33386cd0d3a0a9492b4327821e012c049823d0ea60c9c3bf925a880b05840ae8dd1054244f46c74327821e024c025823d0ea60c9c2028d58a027129c6b6440582be0584924804f016e181c1c48377035200ac12f80750fde1fcc848888f206635b433386cd0d3a0a946a68f6324290c9e809832706ee0e240d4825f15420ddc1c481a904be057c0b0923706ee0e240d4825f080a2a7a193c10f0126012c11e8753016e15f41c483770ae615ac2bc923d04be40fc02780270c0e488403a8e250fde199c3669091064d40ce25384c4a027404c3f79091021e090c11a8093016e012c11e87530c0e40cc910923d1c4a199c36683278d3a0a947018f63064d0a961c28579054a42ca819c24302be058481b8e0ea027043c1218093009608f43a991ff009e013471b81ef1c1d3ca671282051d191d4e6b28d2b1d763a7c027843f004e057c0b0815d206e387412180751f4e1fcc2ea8847214e12a48d88d9a847b012c11e90331a5605840af81a30046010c6e4813b1be6478c3a94713a446355222bc07521624462183cdc1028e39fa152c7130ece1c1211ed0332025024e025810f054a08f46b28ee51a56009c0498457214a390c0269119106e441403a8439060e366c7948043230542960af81610346475a794d1bd1f51115e049804b047a34ac0af816108ae40dc79444579b92115c3a9c1491d9d024e025823d054a0e241bf8e9f0ea6024a6ecc15f02b6010490f4093809608f469582a51dca42940d1810f1aca02dc1c4815f06ee05840ae860d206e1264011825f0086024c6ec8ecf0886414c0678d9a9bb3118c6ec40939b9238741218199009e0fec013837702b60e1477483050c0a0b7c8c88bc716a2039c41280930fb1429611e901382be058481b8214977735347258e3720a6360a11ec38902c2057c1bb823d1776097a804cac315fa395e14e8aaa905b056c0ae818e847b08f405b46df8c46429a11ec6df0c0e15ac2bc849908ca08f420786a10efe20b2716c34f0601352601580271a910a9605b82a50ddd0a5e0208296977706847ff4925809e42947ac47198da24552152c377071248f412f404b816e0e240af837702c20a94025903704be1bba025c0b7054a199c0258439021e0e240af8377070a15e40b0860d206e097c4928cfb1a163484121802f248a10f422388291a3a349c3fe86370a023f7467f8515205e248c24385f7081e1a8c38c8704924b0ddc1c4816102be012c81b825f054a10e4087815d089a112c2228eb51aba442c1348e950332090c92285011fba20946c98517124a29fc03f804923d637aa152c15f02c240dc5dd804b021e))))) (q (q (q (ReplayFast.packedGroup 6 0x3884015845d00ea08dc3f88e892046489477a84c71d4612a485386270ebe3bea263c2811a5e11740848d69046e00fc3ec8210846f05840848d69007e056c1c4828106ee098405984871c4239ac0628d9f009200ac679815506fe01d43f887ef0fe6408c3638847111e1dec75184c70fb2391c147900b227e09b477085d5039a0a8c150845303620af41c983b7046e2d5c42f8587102205a23ecc15f02c2068c03780228ef70a04710802b018a367c25490a70c4e1dac77d46dd82b605743bd4513904e423a062c0c51fe2019c72386dd1cd6057428982850195144e751862b00b63fc402e8d2f087e057477884a7241a032a062c1091ad21b74735851302c2057403482a701891b7614081091ad20e241bb829b0c5f0984289c15b02c200fc056428182be058481b81091ad200f40ad8161050237dc36e8848850318bc75182811c8e04246b4838906fe144c6cf84a90fb239ac14790ae8fb300f40ad81610fb1212673587d984aa02b2289c05d1a5e0a04723862f1d4618ac0238513021235a40ae87d90fde1b1c42447d9808e01d401481431b9a44bc76946dd8c5e3a8c28982811c8e01947b38d9e8c5f01b403480631a5e011c6cf8df70a260a0472381091ad200f43178ee102823a240fe8e6b04da22d44198837108e44141508075046a00a47aa82f11b9918be6fb8d9f1c8e0e241bf838508a608041028e6b051e3a24199826d061e3022289c51308d334bc22ec44b089211747708ed31bee45042344513a47a018c751843d040e3b82140d23d00c201ac69782811bed11a609d8dcc850307ac36e4109811e04246cf84690a260a04723446988d212dc2be856b011e129421c90288a2711a43ec8d2f0212367c04785131dc218bc10080b68c5f01941028a9e8a271f646978027009a01d43f790910d8e11a40848d9f02be058430f91d9206e01a40328ea321fe37da234c7d91a5e009c0848cf302aa38842348ee1089617fc3178e47009a144c03a8f2f183918be0848d9f011e0a060b0815d00ce02dc14080c488d304246cf808f08d2391c0fa8067009511a63178389011e0ddc13384688c5f18243ec8d2f096e15f42b5808f094a15cc1c28579087210fc2248fdd082641747518ed3117e003c00a86310c5e13cc7bb44698fb234bc02680270212367c25b857d0ad6023c252815b00ea1fbc3639091019e057422984691d463b4c3158f5b23ca108c0e883091bee13fc13588c48fb304248798d9e821312dc2be856b011e12940848d2f0fb212a4751806300721ffc22a85e908251f660848d2f096e15f42b5808f094a0e241bb815b0ae615e43ec806300be3a8c6fb8cfb04ce40a4235852522863b4a4bcc43d1dc11f660848d2f096e15f42b5808f094a023c1c4815f06ee056c0b087ff206e25e45158267012a26f2084c4b70afa15ac04784a507120ddc0ad87d90212012c132806f225a3a8a084c7d90092042477881e903ea38846858ee082133f0c74487d9004e023c0af815b1fba07a40fa8fa91c423b843f885ff204606c4912908305a63bd46e6804309f604227e1c1f10fb3391c024807f011e1f647788fdd1f5242c47e14fdd896e15f42b584a5087210fc22584491d463b84769860923e6417400785491fb93f0e03f80491c8e44cc6fb819b004e3ea43f887ef220a424405e88cf1ec609b47518e6b1f86476488085dd1dc21f7c0688dcd096e15f42b5808f094a182402191f29f870c3c0e5831f1d123f0c3b78ee103fa477c71051339c8e012422e8fa90fde42447b18ea3227a1b1c8ec8309226544f630f86291dc23bec2298f1c88bb10fc22584491d463b8422e8ed2a2671fbc848815f02ba3d8c751806d025d385e9028fa88fb309ec31284ab1c2d02f60cd91b70d8e07440e680bd0bba045c3ec512d895233ea885c5b702ed2f2e21f8bcaa1e701747f850eb9cbe3b0c88c8e3aa15337ec0a18ed6a14b16441d1879ca027397c2538e5a9bdf3ef41f24dd19cce111472d4dc59b3610f46c74d379912345e25584a91d4d342e22585ff0a2521c62c8879c907f20fc4384cfb94e22a8c04a8b10991315f42b9856b0af2364c6d184a71b1d14e629c81131bdd2e0621f9220953f37dc36ec1411d1107e602581f919fe019c68780651a0e2e0454f82051a2e0c3c67d8d130dba34bc1238377071209941c2837f06662a6a54fc04b03f233fc03386dd008e34bc67d80691a3a343c3158d0b035e20943638a9e8dbb2e0402581f919fe01a468e80671a1e01946838cfb1a2615cc1bf83850af237141218d0b040a345c199830f0dba1b3469b8d270a4a141464446dd9a1e344c1c4837f1a660a4413786dd182937165c0804b03f233fc0328d0700ce343c0348d1d1a26011c2b98579177e34cc3668d371a4e14942828b369a6f2e044c7804a977f09bc8d99118931f006c1c285790c5a263a5c0c04b03f233fc67d8b8104d62efa5c0ccff00ce344c6958b810431340e18f8c10970333fc0338d0f008e01a468e862b03a220cc4238b811a5e20c481192451a16183c007815b02ba340c11a918f0389340e67f80671a1e011c0348d1d0c5642a25dfc15d019507e60fc8d1d177e114c5df81f91a3a012c03686310ae615e421787670efe149a5dfc04b03f23474689806f1a1e09b4023815b02ba34ac30f86d49703091c15046d5a37246520fcc04b02ba) (ReplayFast.packedGroup 6 0x71c4ba861d016e3b0c76586672226441c763477b801e494405b46d18da2438a234c61d088a02dc69f8d4508d21fbc84890bb229e12a46b092511ab911a66a28469028235523b0c61d088a012c023800f016e0e241bf828f0ec2009c6a88d3f1a9a22d44788f67106e35b46ae887d0cce1b449288423019e35842818d748ec301cc02580710c3a1114023815d00ea1fbc3639091084613fc3b0877b1b0518be6d486350c5d1d86222861d0096011c03a87ef2122108c27f86c706fe0e24147807300e2003c0ae8f5d0ec238c43bdc90d1eb51d8630e8445214e12a405b900b177638ec33386d10d8a25d449286f9a4a238fa12cc04b008e003c05b8e671aca366c01385cf00ea1fbc36382591be601ac721862b1155096605b8e671b363594025800f0b9e414c7728047004e01d43f7909100de01cc08688a700e23bb431c82590ddf09ac317c6670f5e1b3c3614259816e003c2e790531dca18e43338047004e01d43f791b700fe02fc2548ebb047b1b440ec86c4820b01bc0258047016e0e241bf8d4909a601d43f89023047a04140ec828e847b3a7c72d83271126383a082c04b00e608540f080471a9202dc03784d300ea1fbc848862f0c3a429c082866d0479041603980b70cce1b14368866d020a0962317c04b00e608540f0806b008e352405b806f09a601d43f790910036399c70e8d651b3637cc7d39053114e18147728eed22463ba2269d0b50096003c6e884d3088a173e263843f1d75134e74f8d5908963a543778e18898f111422192511d9d08f66bf8f5d1c4901be025807300de08f410a444f889e498a233c6252232074413d8d86847b02dc11e8281889e09ca11ec073009601bc10c837f00d20e24147806d001e119c11e8439016e0a04225844d1bd63c6c75a84f51c510a066f98dd90276372211ec06900da01bc023823d1aca37cc6cd8e43060e0a0211ec00f008e01bc0368069017a057411e924d15022adc55d8429157e131c0898d7a898f11a425587ef1336392a05ecd931bd6357471d8469004e01fc13680bc893b17f437c8da688d301d47d48b0288cf012c034806f00da006c05b8e311b0e399c6a88de11cbe187c013844b24163ea473787ef220a199c31b86c7119e443c73b9113220e39ca22ecffb0f39116644f879c84e71264814423d816e199c31b823c846f38ec1368d92841f2eec718420b8da618e4141915482ab18e48aa4109893a4332067c6350d8903161358458816f031475f8109018a3afc05b84671a5e118c76980cf02923732067c0cf1c4201140628ebf016e119c69784631da6057c0ad814d02020bc474440cf819e373402180c51d7e02dc2338d2f004e033c6e684651dc217fc2278ea308c63b4c21c815b02aa3bd445b88c91e6e408c6fb8879036105560678dcd02be056c27d8102819f031475f80b708ce34bc23188da816f033c05b820b1bee017c0368d2f1d46111422181551dc1082e06780b7018a3afc10580631cf63a8c7698441028a3b841078e88841734bc05b800f0276050c6e68bf71da504261058d68819f02dc067806f1d460fec0358df700ce367c0848d2f008e031475f815d041635a40138fa900fe2a1c49d87f103ba1f7c08b8ade819f042469780b7018a3afc1398d9f00d201941058df71ad2009c0a18237019e3b4a139ce47021234bc0ae80b7008e031475f82731bee01b4751862b041635a40138fa9214e2a1c3f780bb08b31b1c0e8427384e6391a140c0271f5201fc05ec0bd0fdd09ce0848d2f016e011c0628ebf02ba082c6b480271f5201fc3f788bb0179042605b80c51d7e15cc2bc8108846f031475f8e6b1c8e34bc751902b008e18ac0a18df700ca367c92388aa8213018c02f8e7b1d4637dc769852501d3141458440cf818a3afc0ae815b0b9e46a205bc0cf1a5e02dc03d40cf9d5605840af80b70046068c72381091dc20e241bf80b51fa6111475188ed1de20a6413d8928816f08dc6b4816102be40dc71081091dc2056c01c80431a5e373405b840d1fe2367c067844d01d23b4a04cc0990ffa1fca074c0c51b5d033e024807f005e06647d4893f14de2c1c3f880e90fbd02de01c8d2f071208dc1bb816102be40dc1338d6902123b840ad80cf089a3b4c11b80b7018a3afc2e786eb09a508de0628ebf041700fc24d90cc8213031475f9233018a3afc0848d2f08b23a8c027815d1ad202dc0fa8e470c563fc46cf820b1176385a105c20b021234ba105c44302ab3b4c8a08785136a3732084c38906ee056c0b08207041a012c1308033015903160af8161021235a40628d9f007e05541058ea3095208dc13982810046287c10689788503055411b8281041a3b82140c15500be37dc0308e47046e03146cf820b1d4612a421e8c3504123a22139c15504e601dc3ff4273818a367c1058ea30952251a11bc1091ad20a041c483770c5d082e0848d69007e055422a8063230610ca0aac1091ad200fc0628d9f0502388467981551a5e00ac024845d0fb2391c1058e8908d201d43f887ef04e6408c3638ee1244a430c77a87611df5082e697820b0896112477087851da5082e0848d69007e11743ec8e471a5e08dc0628d9f00920a04710802b19e6055403a827304163b8222ecd2f1d4610fc0628d9f095208dc1408e210056429c30e862b1dc207d47234237818a367c69780490502)) (q (ReplayFast.packedGroup 6 0x134c01280bf009602f41078047003602dc03786071ab2009c03a87ef0d8e06ac0338e3722323a9c33386cd0c5a04120d5c38906fe363c0d58ea71a6e0a548b340bd808e3a543ec806d00d237ac05e81411cfd083e243804b0036009426980b700de181c1c4837f054a083c31887d900d20a3c55b924d0cce1b34361844f0bed083e0258047017e009403780b71ab21cfc01380750fde1fcc363888f041d0a96243804b008e02fc012806f016e114c6ac802700ea1fbc3f986c7111e083c366862d0356019c0328e371bce438c8a28eae841f011c7539119098a38dc0338d36817f01bc05f802700521be46a48d412282081438941058d821a6c10785f6817f134c05b810502120a94082804f08320094269806f08de07bc2ea80750fde424405f8c891a6e3d7476140bf809e01d405b815b02c21b7411a80be8bab05742e7c067219111be1c4837f02ba0a44065849d0832429c6448d370b9e38ea152c105016e01bc30386670d9a0a94251869a854b02dc08284d302b6058405786990159083e3d78760820b012c05b806f020a06ac03280670c5a199c366804f00ea1fbc84886c70d8a1b0413590411bba229c3d78e50835718b433386cd07120dfc152908a81b301fc06c4105820a013c03a87ef0d8e012c012806f0356083c035846f0baa188c6b68dfb1f4e0504794446f809e01d43f790910afa15cc2b58579214e108c3688da31bf612a42828ec308de3b5a368c4a7095e364c6bd846f0a0a365a0d5c04f00ea1fbc84886c70096019c03281ab093a108c36884a7223238ec6ee846f0a0a38fa368c04f00ea1fbc848804b00ce127421180650d8e392c41e8dfa893b188c3158e4a820b013c03a87ef0d8e012c012806f016e1cfc36f849d00ce019487586d121221b1c0278e4b1bf618ac082449d8832012c0ae820f093a3224582420f8832083c9269040835706ac85386231c951cfe00d86070cce1b3431685f70d82113e1c285790e7d0096037877f0dbe397c05b84d3004a396c227806f1cc61be46a88027244224947378e770d9a18b487146f9816e134c06246df816e134c037846588ca498a227c439087e499a012c4d3016e009436f8e630892113c72f46df804a10e437c806d1bc2134c037863102be056c09d8db70206152421740258df201a46c384d30fb238c4026806f016e1b7c731898f1cde48246a8802524151b7e37c806d0dbd1be603780b722fa012a36fc1431bc11b763f887ef2046424485d85d50c46423c71246d1894e1b7a323c62b1f59173e02681c700ea1fbc3639091223243ac7b18ea689a7003c01f804a898f44640e886291e0511a634d80a90d39115e0d0803d00450a8e0ae90c884b3187c323402582b60584012406f80de02dc067c03f018b128c8664025804a00ac70384a304ba02ca05fc4a3016501be05b804b001e011c03780bf00ce019406280cf04b20a8c6a68e371bba392c013861d244201d471d87ef2122453c37c42a3809602fc03380c5016e01bc067825900ca0a8c0138d511ab235142348d6d11e605042fe8d550eca35c2151c61f00960194023800f016e01d43f786c71ff20a8c1378e5b1bc2429c0a1901324a2398a151c04b00ca37ec85481410dba3a3212cc04b008e399c6b28e431dca009c22b40cf8096003c26980cf0b9e3a7a067c44504b10316037804b001e02dc15180c509a6131c12c8e9e818b02fc3bd80b70cce012c032806700de011c06286d11ab238dc6f3802700ea1fbc3638ff9221e09ac0678eae8da3012c023806f017e019c03280b70cce1dec15180c5001e36f40ae802700ea1fbc36390910da237743a98ff88da3187405b8667114e453c3688ff904d6033c9288edc8da31a9c05b897521c63942062ce9f1aca390c6f980270c5622a403a8eed0fde031406742a38ef602dc333804b017e0194033806f0fbe0a8c3688e9f1c8637cc45480cf1dd91b4603780bf0fbe012c0328047001e1b4441b910510fa01d401380291ab235146a08bf70c3a453c6b046d180de02fc3bd87df054602dc333804b00ca019c06786d11c6e379c8878eae8da3012c05f806500ce011c00786d08547012c0328067008e09ac3ff8e9f1c6e0a8c7fc47ff8096011c1fd87ff1aca390c013862b240d1ffe025804700e6056c1518ff91c6235346ee8f2f004e380c4ac8a7900ea08643f787f31bb2211c6d982a101a2467a151c04b008e056c0ae8833106e211c8828075004e35440c683df05451f7e5e58ebb088a3a523bdc6cf016d1b4605b8469004e1b442e78e431be622a477646d1888a4902234cd651a8a35346ba8445115108f63639091020b43fc7ad40bf80de012c02380b7020a08f474f8e5b1b1e356403f82591f521fbc36391b7201638dc23480bf04e21b447534761870a15e43d0870488d3363c72d8d59016e09647d487ef0d8e402c71b84690da3012c05b863903b2466a24ec8bb03b22ada12cc44b04b23a52234cd591b1e02dc68b8e951d06096621c8272847b02dc082806f0096011c0078259088a18743b0806b08d2009c03a90a70fde441484888cf047a35ec8a78d97093a4944644449d808e01ac6bd88a71b52187405b860f0d4e199c36890b3093a472a11ec04b00d602dc25484af0da237ac6fd86670c7208f2368c61d008e071c05b801b114e453c4ba87df0ef63b5c3688edc8fbf) (ReplayFast.packedGroup 6 0x2e2a683c1d900ee085a67fc38306ea0bfa67dc0c10045126624c847299e7030c0ec829899130b243824c358cc21e1a407c151101e21ca451c74711453076163802297ef0a9c12f4bcb87523f247f082c90bed2eee2cf8170974f0764061829297173f848b7838e96eb0b241c748a7914e0c12581c38f1fc208ac2fb4adfa17e032254fc06b11812a1e6f7907e9457435c515806908e528ae02e90d6943f00fc20b49bd80ba0c1a47bc59711ed26d62df83dd0f61266e07e81708d7f1afc2fb42e585ca099a4c7c22b243925e61db8fda92eb1fb41f2493b8cbe0abc376492b875e02ac13249258d7a4872486c3d5071d23de0cb88f1875203f4055817091c306f410d48db856a1192462c2c503ae0cd245fc5f70e9a079419a48bb837a17da45ac2c50ef5229e1c18266913b0ba413347098e1245923a6c7430e9a17da442c2c5235d21e60da821a90930ea415581c1107b089c130483b8d6e1ae42fb48338f1a419a062c43d0189209e30f912090070e5c90947ff888624923fac43d22391fce30e91ca8d9b1c8c36645d58c22175229cc59b0a7111ee2d2847a8fc3186489047df8bfa4982067c605019d1f662db888489870e6c261477b87522dd23b7c03123991d9602c91e48ec3013447b475380a644fa26dc3ff09b51d161ff883a8587067c161473f833e1f82112c19d044911f61fe847c8d170e7c345464d8b6e193218dc3c30635113e1d1844e8e27016c82046f98b123df2377c04321f51b7e02c88a6854b183c15241f985da07e20aac61102a91b760228f548dab0f247dd8fb70b6e19340ba872d021a149a345c58f0d151b4607d81708d9b0b1407e8e2c8c9b0f243d54647874616444098fbf02ce238443a462f8b1203b41d181668c47075c873431b8b5e0c6a2eac40f0b3e47822bec5b71f763edc0ba83130f5515ae2d485c68a7303f439184fc8a6316942c385c68a2b358c6b0857e89a741bc0ba44c78b62044c0ba449f8a6e172a24ec5c7092341943d5447b8a623f4208cc3d3023111be1c18373036a0982233c291052a020c44e446587520d6c0da847b16e9113e2c88168885f0df41b882b50d22099220dc06721b10dfe02184f11e350c9e3a29172860f0f7482f42a5807a09740e242a38922127c2bf41f981ba1bf20d5c04d1ff105560219168820b017c81c40e982be058422b40cf85be06c2062c05b223902fe2538f52817b07f418040b78b821f5a059c7f503a1009605b8025017a07e405980bf22fa347205fc0b3017a00940748d21017e33fc0678d271a2607e405b815f0ae615e40b0815d083212a421d8f671a1e068c01f880b004601ac68385250a0a2e9c32f81dd03b2031432640b3817a009407480cf03f202dc0598473101502ce01280bd1a56344c05f8cff03f202dc0ad8161020a1f64687826d201620cc25188470166042611a82a0820b00fc0fc40e9804a02f405b81f9007e0422062c26b04e209b469981551a1d02fe01280bd03f202dc05f800f0212009405e80bf00d234740678d2700ca341c0338d0f0c56011c68980b71a4210ec8e991e5115234cc43f8d3b225618d43779040817f009405e82a303f102f615280b7017a031402540bd80ee033c05b83890ae60dfc2bc81050096018c030805d00be0a3c29280bd017e0c1c7338e5b1bc2398c0d580e8860f033c082804b06fe01841c4805d051e02fc05e80630ae615e402f8525016e057418381ab23ce37741368d7a8357043c0d5843d088e3a6a05fc0630ae615e402f852502ba2adc55f8539150102f6082804b00c615cc2bc80cf00be149405b873f017a081c05f40bd86fe01841c4805d051e018c72d8e31093a02f205fc04b00c601741bf806107120a3c92680bf156e2afc55d841b064d033e067842f00c6117c227442f885e033e01280cf016e202c0fc442f819e113c73d82a5085e033c05b8377070a018402e846508ce38dc6c7900b04da20cc42382a10c1a444484d880b046a0c9c27a81c504060c02233c0cf085e39ec232837f00c20e2402e828f0ae615f402f80b70ad615e42338d931b0635ec21e91d3115218bc6d14467819e10bc73d846506fe01841c4805d051e017c023815d09720fec05b843d1c7637ac306909b1016066c80584f51aba20c484c8dc088cb017472d8e5f1b0e10f4813442f9cf61dfc74f80251a56399c067838906fe3aec227806100ba10bc6e2828f060e1c62227d1930095033e23580ce885f018402e8e431ece366a152c00f0066012a11bc05b0c8d083e02d88f0819f009405b80cf03f106ae11b8e5e81b318ac02d86c72182074205fc38906ee2a5c103825e817b396c02d8e6f02ba017402f8d8708ce3784257827b106e43a45c5406f8d2202ba012c0b700de134c05e80250efe119492d4025817a10e401284d300de02dc1c4857306fe15e431887d90356012c023806d00d20a3c05f924d0dbe10bc55d820f01b2149c1528ec308923b5a152c37f07120a3c1c2876f06662acc15284ab1bd60c3c73f42a59af60c3c6c540d9a49a2aec107892712560dfc1c28515067a2acc26388311066200c152857d0ae615ac2bc8d6d1b4637ec01380d8854b056c0ae86250da9083e71d8d830956392a0d5c0bd0872041640580b6817b02dc03784d308ca1be405e40bf8c6245aa05ec0bf004a134c05b806f0c0e012c05e820f23e6))) (q (q (ReplayFast.packedGroup 6 0x3d960138f64a1d316142c185811999439e2d583bb23812c1e29e8b06a0770e4c1cb8aac8e3f169428547158e2a1c7a7e1c15d1f86060a438c3a310263efc2278871011e40ea86fc06b200d3f0e196838e9b5f06dc6d7427d843e09f2196c32d21bd00460088fc2a1c70b441c750df81be1c0638082d097770ebc5dd46d18b360ebc05286d0a1ab16f488a4f2987a63ca2860c74f026103c615e80f0a16b0f7c0ca50b18082097a833c2cb20cd42a6854872aa15f0e5c3ce50a98e82138429150a78e821d2c7ca4ed79dae464a37fc63b0dfd426e01b908ca133087c1cc87f8a1171a44495506f8bc6183c72d506786aa188a6bac3d303ae0f242db86231aea0cd22adc55b0f3940d60db9034a0bf0ec41c7505d86aa0cd2820c59720821292078c39b01e23c0a829c01d003203227e2c7471f89410620084d0a07719c413150358152097a815cee910d91c0e38184e305a13c9e15483cd074e3c9a6cfc3c91b3d409e16683349b6f0a9c0eb83d31b6d3aee1de8ebaa0271da48094859857a2162809c7750e09403e1098ffba316084242cc34110b10b3e3c982cf071d3fe62f785f30d813f1e00e8013015d35a67dd8fb71ad1123e387858901de123a7d1cfc710ea03947d14ff19e063f9437c4fe38b7a3f123cfc3a30f3d3f761a38e3109853f4e38591648f3f243c48b8ee512e903c6078879e9fa306dc05482629eab04547aa4fc58a924452797cf2f10d53eb61fd8fac991b0edc1de8c8c9b170f5c6c54fc3801e032271bc3d51c6d3eb602d903b0e253eae33082189f4f0f4c0eb82ad06a23e9c41089150c9a409439686a722353e9e1a882ad079216dc7658175016a04347becf7d02313e8e3838e469efb0e0c3114e7b9cf62052772c3a31dc9022614580889eef0ab40eb83f3234205e408c4f5587861cdc86a831a9e6f078c1474f2f9f763b2a794cfbb1f6e06041c18d689e4f089c774890f103a35a2789c59109853c0e1cd858b01e2059a77dc59101e23eaa77ac8131de321b4776c3b707c93ba61d1859110263efc7744d69879235a2774c44f1fc61e72772c8131f7e3f1c16e887490a70af42c880eb09861e7e42982e28e3f1c7c2fb46bf8b220e8c3cf844e817b02f418246bd8d7a1afa770c1e905313b76180804105fd3b5e00b800f016115f61e1857d10213b4e2db83c902e93b3e1d687270b321e8a765c3c92215367e1f28fbd1b3d3b1e11680a120b13b0e35380b505253afe0938f98838703e40e183029d7735ec3d64eb5834a068c1484eaf8b761ec22e7c2950b9e0a42755c60f0d393a9e0ed82929d471a9c3d44e9f858a1c8438b88be9c2f1e548a3421d9f6e385c3c683c102b23eec7db910b063202d442f821d05290486093812100450c661e185b70c9a0c640ba4b758f262dd274dc03b007a0c0a6bfc03b1afd08ce2cb9034811302241194e95937a01ea6a0c59f07563502746c4dd09fa151c4054e89875603e46bf47eb8fd63a0e1c983e69cff207c73dd06302a139de3de81949ce71c1c07284ee9b4f0f546d34d2b8e4634aa72fc7230b36397a737c7d1032906062db83c91f763edc0c04e6b85fa184c18046fb82fa1bea733c3d50669398e036813485870b0c2f04db387aa36ca486c2c51219093617f838f0352087412648bb81fa34ac18182c91175397e07e8e469cb7084c10d8061200d39460de82fe9c970ef41f34e478a923f02721c5bd030538fe3a483369c773f141f34e378b7a04ac0c143eb87d624523cfc8190f3d38c67ec83e489a716c42694e2d844e0a9c1304e258b163892246c5b3091938a62c583951c4b03b40b34e21875206fc6d74e1d875206fc6e84e198c721b0a6bac72d021a35d270bc6a72049383e1d18fc6991313843a087171911381e3b589b49b6f0f246db4e03858a0cca4dec05f137937ee7dd8d9e9acb0e8c2c88d648f3f24243cf406f80de097a6fbc773060523c62cd88f09be70e3c2bd808c9ae3039417e44e589ca15fa08ec5b107920c6c08e8d709bdf0ba41c74deb837e0c0a6f3c179011937861d481bf01f20bf26eec2c50e920cd26c9cd931bb3017c09a4dd18066097a6dbc227051e3fac05a86a71b6e442a6e6c1e50521372603090d89b8b01848dd4dc1a33a0c0a6dec035060536de7dc90249b67049c78948498d1a21226d7c0a504bd36a608685331fa1369e3a7812b066d266e2cd899a9b3f16dc83f4d9b8b1a12243ce4d83858a358439d87931b05365e1db834507c9345e2df83dd1a2d364e16380db05f9363e1cb879a9b171d643d84d8783da0a3a6c1c2c50e760f4c3ca88be9aff06ec17e4d1d83760c0a68bcd1d1a2e26d2402c5b3100935ee4ba89169aeb19346b8cfb902e90606326818102e935b60d38c1c9ab30ef46ac4d69a04a403c8854d658f3a3f9422745638ac63c9a6b1c79504560e3a6b0c3a903821c8417f4d5d8d4e1bb26acc8fd121215f44ba4bbb81562eea6aac7070ef5354632e82b5036a084a6a6cfbf0f3935260af82c71f9134fe2c883a31a7e059a6a2c6550e421e1a67dc0c319f5350607c91da9a7f3f9443a4d3b837e433a69bc2670dc6097a043c16f0156021a699c0f301f2008a697cfd907cd34ae1d590de82ef3ef40bb4d278cce0982690c3a907060ba412f4d1d83ce230403383069a2f3e8c460806b0305344e34d803b2349343e1c183750712) (ReplayFast.packedGroup 6 0x4cc63c86c70f261e4420280b9201607448ec826b061240846d1863b241314843ae4da3a1221b1c88c91d906120744135900b0af61e4c2b885690f2215dc904875d0c6a23746d1520989fe108c46e8d90a0430c24101902122eb23746c6502182661b1c86188dd1b5502e620281ed03fe080c0998c79212202e471c842309fe45d4810879507160e043c8863524121b2a8bad1dd0a3e3612810c1ed1c7204cc8488e53226a3904235909a817307b41018e35006e0e041c391d3066a47cc8108db508aa02e428b814b1c81408602f8105084e01ea202c40523a610140f681ff040604cc63c86c70f2a1e44810805b241e45d4906826f24063aa2906c1cf061223728bac38b070245d2810c1ed080a07fc1c58381204245d69068290a04338e402a90211b0910160f681ff040604cc63c86c7080a45d49078e3900aa3612907d00b00b636428bac387070245d2903ce7d00b638d2202c40523cf0e1c1c081ed040645d619a88c2880b10140f681ff040604cc63c864b1196211c363838b07020a3c8f39175201636ac1888d8ca2eb45d471a51e78392479a202c387070207b4101833503fe04cc63c86c70f2a0e2c3c88405051e2acc8f3900b04de3f2c6d251e78f2a1e446c282711f963932202c387070207b4101833503fe0e2c46e840505213f2e31b86ca98f31b1c1c083871c66396430f8fcb066a39e418890c31eb6073c0298e5d18f2362283ec45f20f931e63c88455080a31fc73886b118f13f2e36390911f9639748e9c63b23e53f2e72c91391bc61e443898f5b217209ac18484ff223e39c4107851f1b1104ce0ff8207118e04cc3258e688267231c10181ed040e00dc1c083870c963a1c72291e71d42016c8e9872d0fca22a418890c3066a3b446fa8fcb106e21f485c84ff026605e46ce84a91d7a11c484651d3840e07b40ff8203118e192c8f38ea11dde481c8e9920d8c6a47ca8e9ce450c56016c0e8883710fa42e4743838b07020e1c1488ee7041e474c6ce8ebd019605e41998df50a0a0c3c76884711811482628f828ea40f081c77781ed1c8a1e543c8826b04de3b9c901c6350d9547ce3ca8793034218542fb51e7840e07b410181ff23cd47ae13586caa3cf39147438795071615ec3c9838d0ae20e042b483870342185422a86ff0bee3bbc19a863706220a44773826f1811479630e861f1c71478e752810f1d2d478676a810f1d7123ce8ee8d911b0a23cc6d251dda1221b1c8058e4d1eba38e28edce411cca402c6cc51d780a609b48e54f1f848a3c7a8e6cb430cf62c6242dc2e910b5109602c85090849472e30f80b2a38b15ac83a8eec9cf703b473d8e24a3830eec2d59078a37f044483f83431cfd237e1d48fc91ac61b1235ac8df0d690b5e3a7812e84fb0e6416b84a7077e09f285cc62b217146f616f8f38a37734bc7d850f9877a16bc87c8e4aa373204c7074d7b9af63e3a879c5a921e63e3a8dbcb0b097e2c628bdc5a922f505960b28ff50b890f0608883c110353f062c985451f810b961d4838305c93f36306869b0f2a3f328a4c4c32292131a8dac2bd1ea93cbe79783e8a36716a41cb83bd0b9222bc45888b91f6e3efc3f68f8f0f360f943968707067e1e1a8bec71d22f9459e2c391670f8629e27d2c6f90e1e3e928d8c3c709393dde1a88f769bbb0d3c6ee4cf387b233ca6a8c35b1aa1457e1ca915e924b08bc4924805878e2012366c3ab0d99033e01880ce87130e6c901437787120094338837704c9203602d880ca2a301948a844679d6a119a8d7c06523691db6328876c88bb161422e51a98786301a8cfc395233d0b3e0af82cea1d70edc8754efd8b523bf42e34f8d877a0ee41db8c189ef748c417e4f719ef63e347b851a587421e6a8d1c39f02d1457e1cf915e9a9b0e5c6a6519f9c6205a28cdc8130c5d465683f8aeea32313cc180518f8b5216ac54a50958b5642527f2cfe51fd9462e1dd84c6a30b01ac8724fb58c8e113c1c18fb4960f3fb454e4a1f8c7e17da453c4a3143d19be2a08b06846308c43374411914e10428c1c5e3086945f61d687a2a1e743cc48a517b8922172277ecefd115d45ce2d48f8ea2df16a41de90788163007400980b0a2af06848ab4d3b8752098469d8264a2d716843d15169877a20ca8b3c5850b0e29ea8afc3a317c1266e1d5899aa213137c884490d82ba24328aec39502d1455e0d282609c970e5c725514b8a7a2bda8a3c6710049442e2c1858116253e4e8858af29dff16142c08ca8864b3bfc1924f73877a38ea7a6cf4d1f260c7c7b95145955e2b1c14e8b00914f0114453449d8b521272272c2c709c90c163bb830489cb0e1c16484e4a2870eac6b6830105fe068469951418342068c10b51238342448a89fc929053a248a884c2c7221144f62f19218a2671ca417f512f8b0a161c2c18b70a25b16142c18b1a96070ea45814b798b0a161c2c08b78a247068c10851218c1a103a50fc60d143d206e2d5881b02e905de1dd8176a23b1e44162915c81c705e407148a7875200fc02188a694ff29fc542511b8b82065a701c06500ce380a885cab9053a2a82880c5850b062e8a4e0c393072e270287fc5850b06327a87dc3ab02b630767f08c1d071d43ce44385c89ef709c41368f7a9f1b09ec7c64e3b872e38ec6c750eb868a200a7abcfbf1fd929fe53f829d15013c86790824b1ead)) (q (ReplayFast.packedGroup 6 0x114468284ad09e634e405e82dd0dba0ad4626423d80b2190c10c85d9047a1b94752423d8bb204cc02c8643043218543ca857b071a15c42b481a10dfe08f43728e4900063b54026844d11f108f61bc83870dde114425684f3017a1b7412b823c8bb304cc0408b8700da2d8c8f985710c2a06842b487950af60e3437f85fb0c2e301c2ec8c11829a3902603c14d1dbd2e1e2fd813323e6185c71c85d91d621da40a68e9c8bb344348ac430d828e374a11ec1471b9d04ce040805907020e1c0d08d191c6a01348f985d91cfa04cc3188335043247cc31b8e8f0c623a1c30b804d047a0c325b1c51708a210c2186d1f30c623a1c30b8b6308963a04140830c8bb347cc2ec86511d0d17668f9861700b2346471a804d0102190c22282190bb23a045b188c7119e1b1c848910503a23d8c1358d8d00ca09448ff8d5696c7209c74586e58dc6080a2ecc4450f2a1e3c2ec88271d16095c3728eaa8bb311140268791118e1b1c84881d1084609ac27f90571d1e083c8a88d8c8a230134288453584de309211ec8c70d8e07443b0826b22e904ce3ca857b0f260e342b885690f223c74290863b0dfe10e43ae85f90cae0c240e98e86810304cc0408e351bca14d474980591a32080474385d90c3e01343ca857b071a15c42b481a10c2a1bfc73e8b63047a231a5b1c0591a32080474385d9170e2d8c7484b878c3e441a5b1c1430ec63a122ecc44523a639f229ac0590102346471a8de5026608047438379070e443c36388c70a6a176421c844d088a3a1473e86ef0dba464425645d98fbe3a4414b813b1b7514d6099820101023a1c71a8de5221e1b1c463861f04ae0c362388e8a810304cc10080810bb2132c09980810bb20c343258439095a050429a430d918e1b1c8ac830c84071e543c78202914b3a7476c882f8c6e47ca2ecc20100b234b46888d09221e1b1c46388351122015c188861f00b223e432284390bb217f439e8d390a0e12b42798d288407095c755408180b2020410191d31a79080e8f9863b0405132e0a08df4810347cc02c80811a220c360a08dde8103016404086351a7a080e0a08e008103185c02c808102660804320830d061e34246fa8de91bfa111410188c72122406c2538ded099614d60a681471be213d46d644cb895a118c0a68df0880b13d46e5430d8c2e476436388c704020c3420244718bf61912202c61700b23a8420291070ebe3ab2202cd1f089a1da474e430d8c2e476436388c704020164101830d028234b4220843d0c8a071469185fb008a4944698430d80b2192c0a08d2c840734246fa8445220e1d7c6ff41c59da21114694413380b2086405cc65123e501660f681ff0406016421c80b9026607141868769070e0e041998439006e0e2c3c985710f2215dc8f285250eba18542098635052212bc2028e5d1c7237a47548e9d061e09bc2238c1518223a5c265853518251016220843d1c8247842388404895f3a142208e7c880b016c4528de3223237f20e2c1330172016421c820303da081c20281c5095d14262738552838b15c42bb852d006e0de41c38615095a104c88884e709ea0c040e28bbb0a123a4c700813d1bad14261bc838706020e04199882f1c6a379473e8dbb063e142462480eb16c520be8f2882f1bbe38e46da8e4f0626142416e8c48905f0c444178dff1b5a37a42fe82dd0de223ac7ad482fa27220d4448882f0a1204f46df482f86221e3c09e8c8b18921cf43858dd4895f479421c84af095a39f46f4813d1b7e1d9627d87868ddf185437744af888210f47208e851dbe478402d90c308e317ec8864425821e3bda05cc0590172081c0f68e45080a3a8431581ff1cd2080c7438059087200dc1c5857107021e3c3c88387066637d4452830f106e21f4818828f1b3a060c1368b87182e30641e484710eca304c2c2882f0a5e3bf424e84af084920be2c28ed1087646ca3b2c5d30ba23af43b28ed088e3081c0f68e4504063a1c6fa830f07020e2c0ff803700b210e41c3833320620a3c7348d9d04da301c3e88c14880b0164031843923e107363ca87911f9504ce02c80b98872426a02cc20700b202e40e68ea08173016410381330d8e080c74381ed1c8a07fc73480b91bea42443c8805b0c561c4c7ad90b922321d4c1358309204213fc88f8ee6839b016410381330d8e080c74381ed1c8a07fc73480b91bea1e4c3c884051b3a09b40298753039a430c30b830924123bba202c20703da07fc10180591cd204cc3638e871c8a02e46fa906123cd02e63ca879100ae47bc18791190c2e07348f58ee680b304cc84886c7040607fc0f6879507021e441c38c7901720ccc02c861f201611c420287930ae21e442bb8de51afa01744178e0123a637a4292805b0eba446431a8dfc905f37c42b885770e5a0c443f28527039e37a4137913b1bf911c6805861f08e237946be882f1c020c447ad81cf1bd209bc22f85011bf920be3c8882f1bd2016c38990b9223209ac27f911f1bf911c630f87950f22101602b91ef221e074488c8e8f1d2609ac901405983da0e1c1c0820301720ccc0ff813318f2424401b87930f22377c20291e51c72453c02c86df1c82108c85d8e5309fe1d7431a91dd1c9a3614253805d1c7a11c403d4405817207b46ef82031c6a00dc202806308be01ea202c1451c8102e605c861723e502e60f681ff0406) (q (ReplayFast.packedGroup 6 0x2e404081fd00b2000c1ad81091a3e073485184411a46095c69441cd8006016405c8255118e1b1c04081fd1a2a042468f805b223234d4389826b05e618d469e910f1a12187c8058d01039a0c24848884121710bce3ca87910d950426417800300b234d402c808103fa000c68a825504de0d6c465884702121b72152c517086107360e78f5b04d609bc68f81cd1a69095605c864b0006016404080b90c3e10e432285fb0bfa34c469c82730efa08f669184471a51000e05c80030d8e231c11e84450c9602e211ec0030d8e231c05c861f01021ddc32282550896192a001c04d017202040fe80030872112c2268445047a0d6c15282571cc10a968059119054a095e12b86dc854b3b1474b85011b29095e022838b06f2095a12ac5fb0bfa3bdc76482811d5908f673291191149000e05c808103fa1e542bd838d0ae215a40d08615000608f412a86ff1cf21f7c3bb8e7484ab08f472e91271cea18543c9878f05e61cac27d84f31b720524732423da3e6187c02691d90612231c4679091220a095473886370c6a397473c901b221e3d646f18e65047a36242548fa91cc20afc6a942558ec2362446390910c2a187c02691d9061206ac13587950af60e342b88569034223746f1910f022a39e423686ff1cb9000e02680b90c3e020410291190006095417982f11e02374c2fe80290a21095602691192016369430a861f23b21e542bd838d0ae215a40d083491e0a1bfc754923f23fe35bc1528ef3104e231c84890b9022a37f403282548693013488c900b1b4a47cc396910f0c8237f403482551ade48fc8ff4255809a0a940418ef3206e209c06d88cf1ba644148e840038172192c05c80810c3e01348ec900b23e618d41a481ab04d648fc001910f0612231c84890b904aa13fc05c808103fa0dbc7af878323b50dbe3c18df0800701348ff83091b5635dc03a80291bae0bc41528003104e231c84890b909fe04541b78e00869347cc31a863720163644758910f1bd248fc032804d23fe01d46ad8029010643dc6df429784ca0d6c36e4255a17213fc30f914f02923d647008dd706de36aa101c79507160e043c886370a020a3c36540b98102081472280591a5a07f41c5837906b6080c6fa8255008a1b7405c8ea1088610fc7688ebd04af0afc928826484ab0d6c10280591a5a07f436e80b91d4222a43b58eee840702041aa835b040a016469681fd0dba1dac72280b91d4201140268e6907160de477782031ace099401387ff1da2494475e843f23fe3d9c3f78d9d047b424485c84ff0ad9080e05c8ea123e6185c022804d1cd2068410182bf1da23d6443f912b115607446ce826b11b9080e7348ebd087e3d9c6ce80650106008c06d8dcb00521ffc099c7831da102e68f986371dce08d40268bbf1cd1020602c8381070e02040998203047a02e410c86e5066a0d2475082970af615a43c78791056a095c15982550fca12b481484a5101a153c3eb480d8f221e1c2e9833a8fcb114436942978bb2036c14b87870a2e398a1a4c0b9040608f40998059043239143728eef22b220dc43e8f591da210643c891f30c821b641a482a701990d267779159106a2174188878f0f221b74169834907be17443eb436f80ca036c1b746e5829a1da476844059d4201d421c8443028e12b42028ed08da7053476845d9828e372a17dc5d31d7108f61018059017234b2107c7671a79080e0998203047a083c17d808104a2036c60885d90da617f40a68eda8da7111412c88cf029a44144068fa900ca366217dc25109f60bea2ecc13300b2190c10c8203047a083c1288c110102036c22280450af615c42b485770bb205344068515002e095490b45d9a3e61e3c2fd85fd1ae63bdc12a84a322790c3672081491b690bee30a87930f1e1cac17d8251829a051c6e3420f840608f4222804f00b2190c10c81330102083c18682510eea393a128d1f30c6a394c30b8615008a15ec2b487910bfa441c37888c9118e432c84890bb0bb2105c25684631c7a12a46c2828500ca094406686d30949176627384f50e220b746da430d809e10648f986430c8239343b18e4f0bfa1fd471e8463095a13d40a38db4841f08f410191f3026602042ec86350a321d8c8f986170dca0c34222820f0fca441c4639151028e35e23f2c1471ba91b9622291f30c2e185402280db09ea105c25684630dca3b14764820f0bfa3654032880c8dcb111437288c7220e3c045c088271ae6128c77b46e58d8e42447ad8f531ec60c24253813500ca36922ecc203047a1114027841923e6185c02c8643043204cc04087910c8217643ba8f07220e231c363909103a2108c13584ff20ae3b347b191511b551766222804f11f108f610180590c86086409980811a2208f43ba805b23e601641bc83871a7217f42ec84ad09ce13d468280bd05ba1b7415a82b30dca34f486186f111d51b9614d878f0f221cb428c8c7118ae31cc87c8c6e8bb3016c21c8463112a348c69e80c50c6a34d211ec05b00b247cc30b8d2908821f9469e86351a6a083c3258d01118e1b1c8488f5b03a23d842114203a3e6185c30a80590c86086409987950af60e342b883810ad21e441c381a1047a344468f86ff0c6e0cd469e8d3506221764694888b0dca080c6488d3108e2231c36381cf0d62321a372c059056a0a5c0a58d048bb301641bc83870dde) (ReplayFast.packedGroup 6 0x30447604da58536000c88b82149ad7000c6b58da51c4535ae12282431ad52406001838b06f2097c40588f88c7f0e2c1c08501052218fc4804dd58f0614526e9c7831a51373e14d8dc3800608526dac7831c3536961238d4a984b481491d4205840a30926d1c0031c4e09147794d9b8f0614926ccc063232535fe30880b89af30d1c44a449382e213f401f86110926104a6bbc26504c2020c7ff473b87a6089c162873b1a9205841bb8d7f0046380c79b43d187a23aba1bac38306ea0bf26b9c60f027103a6074804a9a8f20147dc8f429a871dd440348ab877a16a42c288aa9a0b453445848278722209a65ac6b11df9222e3a7888a9923439c87782711df9322e1ca846c98f30f2c63c434b86964122643c3cd05523faa63cc34b243531ce1e484c698df16148d24c5787f20fdc10d4c198006086a609c7e70f3930460018269048a398247cc38b11f1301e0838170970f16a43d44b63878620ca0b2c53d02c9287e19f921a91f3000c13048f3a3f21a2a475c39f048e05a246ac00307160de41548260916f0aa42a748ab872e41da452c391068e3bb22e2c5870b8922568c58fbd2485222e1aa91a090ff170473b487d8b8242d243dc587072a470242ec585072e4702420c769136906461ef8190907b14dc089881a906f41d41f24835897617222e2c5c5105f3fd41c44827868e0f92406c68f10791f961d981708ddf0e9437747e18e3a0eb4180477d858a0f5c71f470988de1dea37fcfd902cd1bbe162834b06011b961cb8d968db70b141a586d387960cca35acff50b9519f61e38efc8c2b0ef424e461387ae37720b2c0ed02c9175e83285c28adb0aa47f9454f879a428228cc2431e490bd617a84ec8a2716ec2bf4511858a4172279cfe50d15067e2a085ca833b06740cf87f885ab164416a90a489970e94162834b0c8d129e8cd88b088db0ef41f244638746110e4098fbf1b36113a21dc70701ca34fa21cc5e30bd61a7a218c61923ae402c25585d70d690126024844b00e91086027802b0a2510661238bbe880b18f43c3436f87463f6c8524349869e4132194ce5d1cf2140c73242f38f9e065a178c7e11d510afe3758272808b445c0224285850a0332152c0550952406a14bc6db04ad0a06398916484e71e3c3c883f70ba61f5a12bc7950f220a0c70c425587f21f5a102ccb50d6232fa101c2031a3e3a5c2248e9c8407080c691843b1a51080e21f84431d7107ae8518d23088a3a5a02cc19b1f5901163ca87910c6e080c36d86c08053132c743400380b200a400181eb0342011430980b91cfa05046f4814d028e3a746df84f32031011602c8029000607ac1c5857b0342011430a91f30172077c0f08e7d028237a40a681471d3a36fc27a908101b6400c89b90471bce450a05cc7950f26287a02cc0290006016468f863f23e5020646a87090cf900a600181ef00b21e543c985710aee10640148d2d0c3a02e40408d290c96231c848914f1a1218548f990b303b6077c31e8d350a460812128c585236508167ae8f5f1a01073628c807c821318e43ca879109521b2c1468d00810302e400181ef00b200a4696861d0f2a1e4c30a91f32166076c0ef863d1a6a34f432588c721223d7436f8d011a12020469184a71082424a040c00303d607a41bc838708c6020205cc00303de01640148d2d083207ac0f48379070e10e485184411a4634a4040c0b9095900a600181eb03d207bc1bc8387010200a421c8443087e12b47688ebd017313cc27a830104ad00a600181ef010207ac743804f08321e543c9861521663b9c084887b10fe223c3fb80b9004e00a46b38dcb0da60afc27a8ebd20d2121c81941098102000c0f791f30c7a3bbc3ca87930c2a42cc77381df03b6185c2368f5d0dbe13fc6ce8f5f1be902e600181ef03d610147434081888a192c040800323e618f40f081df03b61e543c986152166111430e88c7212211b427f88cf220a04240a680b88213111430e804f118e424485d846d09fe129c25481411b4a3d7c6fe40b9809e01d401380290212043409a80b901b6094415f8dc2821304246bb86df1a8d042608486df1dbe0afc76641099be20afc6f640b99a8640e46a34081800647cc31e87950f2618548598045088a187402781eb1d1e3a4c32588c7212242ec7ac84a71d0a3a0415f92511aae3d94745407d8f261e4431e83310eb9000e02c80031a2202040fe80b907160de430a81091c7201f471e828124720a5a03ec571034218542b487950af60e3437f8e53089601f4720877d08a21bbc7278db50fbe00a44679105027601d46ef8047054901f622591f30c6e3934022905b11921fec0a181491bbe36d406d806d05e2040481b86dd02c605ac03e82351a9e009c04b4109a3e6011402c80031a22020405c82050832013c22281091c8207342398e3d217a129c72686351ca642b47ac41cd8006020405c81fd1c66016468881091c82111420c91f30c2e0e2c1c081cd004e00a46a78db50936055472785fd116e231c848846d1eb2453c27f8e531bbe18d419482911ebe23ca0e6c003010202e402c8d1102123904222804f23e61ffc03a8e53220a18d4467905b1c99042630a81091c7a118c21082731a9e3d9472441098efa393c2fe8445009e47cc02287f50fe6393446388cf0c6a42448828e530dbe01d46ef80291b6a0bc427a90e08007)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c05980030106389c72685ff009a074a041c05700ca033c00181c9009a0314041876b1c5d0726032861900ae033c027800700061e543c78e051c6617fc01591df1192408c0d8889305a608d40e48d4f035e07c472441c9809e072402b41cf80063814015861923be23248118893046a17fc0d882d31a16353c0e4c78311ca0c32062c619000601348ec86c7118e1f7c04187771c55020e2ff81d280af052403280cf0f02001c02780b3067e000c3c48d151a46344469a8d0d19de0fd40cd861f0bfe477c06288c9118e347c81186c711b204246808069047a023c041826f0012000402b81b1112634241cc8f1d1a7a07240e78275049e09ac86e812b086a17bc01f91ae849f1e243c88c7f18ea1e9c35583e322ca21ac37b885e83930e64004819b03920c7415e824f05021aca127c6650cc6093a137c0031a1a187c8ef88c9204608f403488c70d8e17fc8e5826b0ed6437469e910f02f2342211ec0031a1a1e543c78cfd005e06bc4498d31046a07c6371860d0d39052603280cf0f02001c02780b320a208240018e331c1239c46c485ff021309ec02991ca80cb001c3c08e69047a1e040678007009e39140598ee70f063b440018e1f0056482c6ce814900ca04220a4c781000e013c0598ee70006387c72280cf0056482c6ce87831da21e440f8876b1dde0d541378c7f063e05246fa91891b9509be3c080cf000e013c0598ee70006387c7228e690056482c6ce83f50ed63bbc19f835518fa325418f8f2f1bea05e45ce41f18f02001c02780b31dce39a40018e1f1c8a033c015920b1b3a1e0c7688355055e2374084c1431be9033e3c08007019e39a43c1826e819f001c067878303e1033e0848e60816702cc7348e61019e04262238108819f02cc73480031c1217fc719861f0eee1dac3248e751cf2232446390230d8e033c8878db91bc6431c6e140b38f221b643c187770ed6082414280b2846f000c2ff85fd1c5502ce3c880b304060334135828d053e347c6918d011a2212a411b40b380061e543c886370d8609ac137828d053e34f46868d011a22186c2ff805301650a7e14f85ff005610c446382a50d8e06ac71e443184b2192430d8e52854b231c46786c7220a06ac0248d84853f000c7028e2b1c5e06ac85587de851b000c70f8e451dde36743148053184a34b2137c1f11d7a3b44224823d841234b20f8c209047a112c2268eb8809f001c3c0804f03e21b6412b41f19cd21e0c1468e611cca362422380031c1207dc68a802b247e0122027c781000e07c4027409b9eae21b2027ce691cc239c404d8e5d000638242ff81f70fea013c68a409b800638240cc8e711cd218642ff809b03461e3c05c81f723be34544649023005606c4308860d1cea39b43768663197a28947e941098f06399204dc09b222e08240f58ebd1a5a10fc750409ba22e39a4730843d1cb9001e3c087950f1e0a6c480810900720a94338860d10161de434e84870d9e10c40fb857b0ae215a42bb80071ace357c2238dd4800f0a6c1c583810522000c25c800704d2387c2238db4800f00bc121829f1c8a09bc5df82a1000e026c422429f867e1e3c24492451052211c3fe88250d8e1864121802f04de44645e081cf053e001c1db836f013912e60018ee71c4e39342ff92450c3e382a230cd671abe10f46ad4431854a1e5414d89010f1e183434e86cf101604243c0838b0f2615c41c0879103ee0a44230860300c6017c02e90bf0c82060c21884210e5a2e245dc8c2718421f6412184ab1abd108613884211b0910c600182691c3e38142188d8088c3000c7738e271ade118472642a5821246b429a878102120a9414d8901071615c41c0879100c2018c02f805d03060a3c32584b91b4236446be83f7048a22a453f87d917d5192e1c5829b07020a3c25c8d848a6b1e0408482a5053624041c583810c060184031805d0a6a0a3c325826d152e304412287191d49192e2fd8d9c8c0746b408445fb9b2a10f46c845359c8a38e421e8e3c891338f422387831c8110862bd85710ad215dc136924a854b0a6c48080030af615c42b4857704d2387c71185fb054a40fc21084471c361dc471781f70c36381432288c70d8e443c83e8dda884315dc2bd80030ae215a470f82a5207e388c2fd829b07160e040fb8e0523ae360428084210dda368c1488534854b000c134843d1c4617ec3f988c721220a946c0805d084235ac04181f7239e3812210c05d0006388c134857b0ad2464c2528d4b09122f92084c29b12021e040018da51bba1a8c08482691c3e388c6868e1108962fa42fd87f30dda231c10a9091054a0a346c041098536000c21081eb0bfe085432588c9118e408c8488893000200ac6918d1f0fea406c0848d3488433af47718d2d1d42180c21f84208d47377414d89010f2a1e3c306880b0d3a1a8c36789b91d7a34b46b38ea117023b9a4dccde70536000c3c9879103d626e45f58be70d02085430b81db23be2ee446486b1204649146b74de78006380a6eec29b1202000c3ca878f1bba1834405869d0d9e379c701c2691a1a38446a58b811c4d379e1218d6719fa19b46ad4ddd8536000c6088ddd1bce388c771866d1d49379e6ee8d6b007e0a6c00182451c3e38442fd804f0fea42f46d184a91b020854146c7950f2218e414686ca9bbb000c68682451a6136963c08da49823) (ReplayFast.packedGroup 6 0x1fbc81186c7212206c4847871323b23d8c13e8f528213000c1c3837905fe3a1476d82db18bd03663b98028819f013c3c7879101b200a402780070c621dcc0fa87950f261d9c32b90bf209613fc06781091d09033e3c787910892053406741099db63b7c4568e40818b031470640d98092080a067c0491d01013e014804f0f26001c3ca9123010503160a68e1a81670d146cf40978006025c7068e2b05ba36c204bd09f05b60b7c6dd4093800635ac7048d53049639b2027c02903f6001c027877f07020e1c04987670669024e02f85710aee1d9c9138523026a004c03d404f8efe1d9c0fd90510ae215dc2938007009e00d403d801b0f2a1e4c041c6512355014e3e9818e809f0e041c383330006013c0298de51bb60b646d640538006014c0a28dc705b2386a02bc0031c5e0b646eb405387160e041478e931b1a3a1472c8e350a0e09b4681404f80060e1c1bc82fd07020ccc0278e931d0a38d46f28507063e3122027c04f027a05146e3404f9b5a052c6f84029800e000c1bc83871d0e00a460c821300c2013c02982fd2326372c0018e1f1cd20e2c2bd83790ae215a43c787910aee359c12f901504861dbc5e88bd316a220ac0a5813d01da16444748ed11bea17440e68bcd1dde16a42e388b11f7e21d4302883880a7306400191ed0425013e60c80030426018470f8e8705b246746e54029800e013c69680291a5a000c7438379070e014c02b923105fe010c083814d09ea3b4202bc5d91d0d014e74380db0bb1013e4008003000e0de41c3804f1ef60bfa027c0031c3e001c743804f05b60b6477592311b95013e00381f31bea0a6c74383810f1e1e441c383331c8a0c3c6288c4f028a3b441fc85d1188622ac625404d8f1e1e44024c6eb0ba60952003c781000e01240268d2d009e08240268d2d20a239a46ce804d1a5a000c70f838b06f20e040fb8e45051e09b4029805f2326359c12f809280a715c41c085771bea060c54081131b362afa027c00700921e040268d2d041201243c08007009a34b40278d9d008a3b9c25b838b070239a488b8291084239146cc8e690c4a1d4c41887fb00a6000c70f838b06f21e3c6b3825f005e01fc8fa8243205e106423b809705aa2f02027c2090c7e015a026c04d057e39a2026c04d0ed63bbc88b8ea10266000c70f802b0ffd0136001807305360852024c04d00920a6c0018781009e01cc10a404f809a0124003878106f215a40278dcf00c636641fb85d3032e01ec01a817080af018c8fb404f8092013414d800700ae24043bb8783046e013c8f280030072020c7088e390c8a232446390230d8e49148058d5b1b22126c86d40838072479414d84410c8a231c363903123b501960018e1b048a478202bc049009a1e048f285710aee1ddc3b58783046e148c21888c70d8e424402b8e531dbe3ac480587131eb6453c6d5826b06123d7c70040579b9e15dc2b88523000610c446488c720461b1c02b8e111c7249148058d5b23d2364202bd0910d8e0a6c36f80571c82476c8a88df080af000c28191352172011c7029193248a353a026c007096e000c3b581f7222e01346868d3d1a3e06642ff861b07f6013c3bb878321da34e469488c9118e1bc4281909122c2459439e87390846424c1e180550d5211e4246404f9a3e11046e9404da22e013402481c70536013c00384b7067e000c1c583790f1e1e441fb82730ba61b841aa835b04c2015c6608c7f192e318c1cb811510b1015e02b83bd026e0f9443588731f6e221c18d849f18f5015e62991b518e9013e3c080070ed612dc2b8878f0f2215dc3c18523197632e41fb85d31926094465b404d889a11143c18e9c8093001c3c0804f009a38cc02481f71a2901263b580490f0639e4732844d24c2231c8488f59222e3972026c003038e0854026861f00921e0c02b8649118e01948488795008a1b5c72e80d9217218d419440658092013430f878300ae192446490231ce2019473686e104e501960d781091aa647a46c440578c3e39942208e5d00c6043c73684711192408c0d791931aa5013e15f8006809b000c15f8e08800f019400380498eee08da003c057000e013c3c080b3019e01940268083067e000c3c4804904b2232446390230d8e06ac1df876b1c5e33e401581b111260af484c88570646050c3c18ede80930194003804f0f0202cc0678057010601244648258809305240628065000e013c3c080b3019e015c041861f0336408c02491648293001c02787810166033c0328057009a020c18e861f02920cfc001878f0f2228a4513821507ea192450288c7072e0f8c363886b03563edc4028a20818b001c02787810166033c0328057009a020c18b831d0c3e0cfc3c4878f0f221bc439886491982231c3bb835d0d8e33dc7808c97035609d41cb909707c50126003804f0f0202cc067806500ae01340418317063a052419f80030f121e3c3c88049198208541fa8c97072e0f8c435886d1f7e03145f582b5197d031611086750ab6217a024c61f00061e2432488c7119e1b1c88281ab0d56088c7628e2719ea00ac0d8889300920e64364408380061e3c3c88e051c7a393471981990bfe00ac0e7861907ea477c00488c91196408c447876b1126394c11a808322ca198c72486e30d4232fc3eb84870d52170426040838de21ddc727404d80ae01940678781000e)) (q (ReplayFast.packedGroup 6 0x209a067c227051e3f7c6b9825e818b0e5437f8c8a817f204c7df8fa2813b03948dc40998d4a13f204bcfbb0b9901f6229878680cb0ef41c885911fb9016e73f817480af204c7df8e0f1f9e1e6a02ace311c49013e129825b071d013603f80991f5101162f5834f058a17b42f188be807f199c31b85f6806316042e3402b8b722342014c03f114e105c30887a2800f13d48bc4001805600040148643000e000c1bc8571070215a40228217042617441fc81950306017c8638030808b001c014802b0c86000c0228216809316142d48c12808b001c014802b0c86000c109805d00020de42b4919d006300c48c98170805701140018387000e0de401582fd05360124000852f0f1e1e443ba809718c2318c2e883f918ba22ac629402b800e00040018379070e00ac3ba82fe8057001c000802b07020e1c02184f5082a178c823801901b6401c3b48336809300a488b878f0f2201140f9804903d5011689480070052190c60c40318ba213e2015c02b00021e3c3c882af0ba20952017c5891f4900ae00380290c86000c0ec91ad0435000602d91170056011402d81a30052190c00380030f2a15ec3c985710ad215dc000903f0c3a00bc018804d0c7a17dc88985f9012e43b402188c72122453c2118ddb008e01540f3833101b6360467d9002809b000c70687872462052c6d8403180b600ac00085770af6000c2b88569207e00bc0038029008a190c1bc838700621cb42918c5b1ef61e1a018c05b005600042bb857b000615c42b4903f005e00a430e83fb000e01140d181c70f2a1e4c1bc878f0f220e1c717863d0bee444c2fc860d05fe43b420f8e2313aa31846318c5b118e16cc292874f021a079c6228e2d07862f14192867505821f6a017c00309fe140c2828e2f00fa376a000c0070052016c02281a300061e543c983790ae21e441c385770bfe00bc30892310bee0bf430b863d0c92148c46490230002318c62d81b103be00c462287371bad000601485ff000e016c02287930f2a068c01786110bee185c32488cd202e231c84888c920461e3c001838706f248c417e872b09ce15dc2b8863d0a461c1c0158791009a013c89a8503000232ec65c841f0a86224c0ed8585234a308c47e8fb71009013e73e82d91b7d013602b8e92805f00a4003805b0346190c3ca8793005e183420285f6805f001c01485ff00b600ac0228643005e3a2c7528ef70c3a43b416d88c9118e408c84887870362453c0008df9084613fc03e402f80060e1c1bc800705fe00a42ff805b00560114017804d012e187487680431192231c8119091035e453c0278d571bca036c821404f85b605346ff809d1a7100be001838706f2001c17f80290bfe016c02286430f0e1cb401781ad178a408c47c82b51192095c87682f0805f1e440228c63048a317c3e787d118ba314c2d483bd0fd63e3a015c04500b600a400380030af615c42b485771c363a142ff80651d3a43b446490232106371c9188edb009e48940d6802b005e34a428a81f3101639941228ed4813b01ac03d4065a22e016a022c0070052016c0228707000617f404e8e1b009e445c03240b98c3240b423840659d3a18747058e9d087a190c0e280031c3606b403280d8813b01143838003070e0de417f85fd089a110422391171c22031468f8e97021e3a9404e8ea90c3211c44649023035a09140f98e5c813b000c70882970dae39744808245179d01160d18045095e35fc7484045817e02740d180cf0882111c02281090266184405c91e2826710947644045888e11040d181330172184476480451e0104ce3ca87931d5a3aa430890b28213033c22080030c32445c7568e11246236fc238902d2105033e0678eda81b307cc73240cf8006386c2ff81a30f2a1e4c30892310bee371c30b8e0b210502fe0d1844d088a3b6c6bf8e9c813b068c6948d39088235fc68f405b8052190c0038003042e016c04e803920620e042b88039211a0ae40c187cf0329027600380030052190c109405b8052190c0038003042600a4003805b1002027405f8e851c8237c489c88312046420c9188dc6817f02fc6f29231027e36ea05fc145029648c46d6409d8006383404e88011bb502760019231027a36c202dc029000e000c11b805b1c1a381430f809d012e431c6ed910d227102760018e0d1c3602740a28dda813b000c7158e1b070e0de417f86430af615c42b48577218e13f46d884e918b211043c38f1d207d016e40080070052016c32180631c261e1a02dc00707020e1c1998029046e000c1bc82ff0c860e2c3c985710ad21e3c3c885770a4a0fe402487d70f0e1d742f1863500b6031401c8415082613f4243807b0032017408082990bf6058c0b582bb08c208d4017807f0366422404e405ba3ca192446386c72122033c06c80bf00b60bec3fa8ed881b339f489c8de8819f390471c80bfa29e377c6f680bf1bf9031602784410099013e74282db1db5013675682db1cf900a6014804f041a0132041cc71179e19ec634404d8052013c003804d03ea020c3b98d38810734440018d0d1a321e543c9837907020e1c38382db05fe083c3968311066a273c041404d80521dfc0038003018a00a4027800703ea033c06c804d0c621ba43ca87930c12288c2fb404d80561ba414d8789009a04240a68cf11d223a0473e8e35240e181431580750fe2) (ReplayFast.packedGroup 6 0xb5412c825700ca0e2452882bf902622c408742578e920afa11ac25704690bc60d181a70e9e0cd212bc2d500560c2411083a906e20f7c01587cf0f76095c17842858e0e0a12184c35b005502762c8839507ce027471d42f183420bc452f42fb834e06848d342f3869a231212bc1a3034a0a6c12b8ff905210bc62c88f731c960276383886d013a0c0a171c1a703420bfc21d82fc85b30a6c025413183460d3c098833885af21ac7dd8fb7056d0b564c183df05e50b061cb89790f3508f611e8367091d0afe0d181a707ae417215ec5ab20fd0ae62c28d8e84e705741394055872a015215bcecb1d864092152c77701d50a7e1dd83b713250a5e35d8290851b16142e3428581ca3f02127c5a90f59012e075835b00560d5419f804b126e248c497893312aa0edc15e824312be200c247867b1296256c10a894084871f0c4ad416d86b627441aa89f3057a0cfc0b6848f140d05b61ad89d106aa27cc15e802b141a06540cb833f0bde068c00d81a10b36093c142816d04e628642d483c3236a282c2de84dd245e090a142c9f3003600840d08e47141604d408a85370509093e0d18015003606843c28551049d0a167998f4f05be3d12140c9e313f2294c52b8c8d057a3d5411e8a491c8e28fa10ac1a3002a006c0d0865d042a100403d427d8a7a00c213ac5851c7509ce3c883dd1fc109be2d087e484af27244df829d142109561ae80ea80970fbc1fb804b12321984000404b87e206940d3838f002a006c00f815b015a012a129c1a5034e0e9c8ab9147071d07ce1a981f280df0e9c00a81a50342007c15b806f22ad04c60d1801b0042069c0988e67026907d634d915683e7068c00d8021034e0f2c0fa8092831b0d044388ef081e30edc1dc89c281d7068c00a801b03423fec48c402b8fa600aa062c5912291024e0d181a70da500ae01587cf13cd00ae07880c50f8a005401081f307220d1c015818704b204043dd80930b26391c38380eb1316298c42989fe81d7164c7238707068e0e442a585b9031a261c4fd80eb057a0b8c428886d191506361de84dd068e0e442f7801b00ca25b41f282bd10da3efc6c785550b1a090c4bb84010865024e521897d00ca291a015c0c5129603c42ca854b005613742f7801b0866024c27e845308aa1ddc8a0409381e216e42ca87c503e6063401587bb0f9e3fe42f7801b086613740ad816b02da100400d801f018e17cc2f481a3034a068434d848504ce15fc1c08299227e0aec6c48e331ce2024c13d8a968057152c2dc801b0042241416b802a81e303c40c387cf125e28444a883911af226a2078c7c501e208d2127c07b042908d63e78a5a81e303c43e7898281e324bc07881f38f9e2842078c7bb0f9e019452f40c58f8a17a40d18015004217d40d384e70e56041c12a8257031a093c07883d50f7609640f98589046a25a44f089ef1c5216bc40880c51f6e0cfc8b68f8e846b0d1c387825283e7068c0d389eb03e6261c526839b0a6639ec0868355066503c63e2825504ae063412780f104de0e5c3878969139e38a411a8ef484df1f1412a8257031a093c4f5898713f6162c1db824481e309bc4f5898701e227ea137c26f1a7e25a2137c26f1a7e25b2137c34704bb0af4247424f89ce27444b88a15049e162c3878815112e13bc505825913e608d415e8efa84b3068c0d383d502561d3c19e425784aa005401084e7020e17a42fa87c50e56006c0c3892f04b228544cb870f04ae097479a81310a961d3c79f853f140609b61aa8c3484bb068c086811314160d548814257932e006c010812f04ae27ca12cc95f04b21eec4d8825b877a08f212cc3bb047b08f437c425782223cd212ac0ef125d094e1aa8f3a849f25c47818a0684971c6c723424587363f72121c5230a4a1cb40868f0a847b24243f68826846f16ec7e2423586860d144e84221802a00840d381a105fe0bf43918102841f0aac406420d82b61e3c1d98fe0840710cc294417782ee0fa20fad0c1066907ce4f58347142903c61a080f083e31aec3d841eb961612f45924139a39a2aaa01dc139074a0e1401d8f50839315cc2bc85230ba220b209cc1c9079a3f2409c846e83a716145bd414182823c3c7a581471e6105060e98f0902823ce20e9c13d02763c5a09cc1eb0b82074c1e681c9044e0e945ba803b1a920974181860b027207c42338e1d0ee621e20f8c25d0606182c3d08fe11a92199c36784690d3633ec055818e82730a5409c828e83d707ac3e98b3c83d7074c04783cd044e0e945ba81c91fc235243e587d5109220ec8398467014a02a474d8d3b167e29dc38386710d7d074e1138fd6839b40f43c340539776063a01dc22703920e941e6803b1a420ddc1c7403b83920f3411383a502d600ec7d982e9071e0574029403b839a0f34113803b0392352423386cf0f7a3f9a0e7cb3d09762c920e6c3cd039219c40128fc905da089c1d28b751fc200ec6a484670cce05ac5e590b30c6a18b42a78cfb0f0e17440c741c9870e0e9400182ff0ee61c8400187950f26084c48c81db0bed071614a8eb519f506ce001838b11f2097c367846683630b147cc41ad8f16162442641ab853a23fa0cdc5370b8d066639684d2829b1694018414989c6048c2934143803a00648a141338eae1d442fb410f8a6e14c2084c3971e1a0f9a06dc5a90b021f9c37c40d9877a))) (q (q (ReplayFast.packedGroup 6 0x9ce1e9913084af0e8c22e402f8a7a1be401789070aba221c13e4255854e046211dc3cb055a188c8d081d707061cb4751829082d30da411f823b1a5e05a2121c6b1106508d6317853d0d6900ee1fb803a802b00541cd4221802a0e1a01fc015007d04ce00a8132808b0054022420d802a1cea0fac0151aed06ce00a8d32834f005438a4121802a04820d2c015214d068e00a82d48343005435e4189802a22ea0bbc01519f505be00a820c82db00541934131802a3e52078c015107503ae00a874c813b0054900404b802a1a02015c0151ff9009600a876c804700543924021802a17da00fc0150045006e3388d5c802b0054015801b04aa065a00ac01b00960054012895a802b006c02581a1034a0ebc12f813104aa03ac1aa91570ce2056c00a8021054a03c400f83b5013a06cc20840f18036012c1d7802b034a068412a819504e603ac1aa835b067e097c0b5816f0502283200fc95f003e006c14b816c80571f1401580f10036012c0d18d508263006c2f985e9075e02ac0fa40f18036012c2f985e9034a00840d381a100560c243bd8fb304ae3f5c3918d1281a31d1c4da409d81e20c32049d07f1f7a3eba006c0d1005a003200dc40507f2090c1f880930fae090c1f8801b013a0a6c0988a1081270a6c121809d07e2006c049813107f22842098c95f046a0f6c14f81310b1a16240158a3311e2252a098c23502120bec71d4093813a0fe48ad8273075e065a00dc3f90126006c0cb409387f202741f8815b075e024c00d82430fad024e3c883d71fc1006e1f8809d00560d3c12b801b0752069c0d082ff04860a6c110818702d628441fa809305e20b8c4e589ad02ee28ea049c75f0261006e015834f00360fb4049818905e24392208c15b075e3f821f8c2b501390bee383867107ea05ac17d802a813b0fe404e82430536257c49b891f125241144358fbb07e1027604e83f9126d027604e824312aa0f6e0c38234813b090c4af829b048627042c285c1124624a44a383b90b4e042404e90790cf6252c83d83db12811016157895a85c7069c0d082fd05fe0b8c383891b02b603f44a58589013a3dcc1da90d112c502761cb83e710da3efc0d381a10b121be471d892f0e0e0d6c04e82fe87eb06940d083af04cd0fc67a1894687c713742a2852687b7100449e43b1872e02ca1cdc59b1ffa391a1ccc59d0f450e1e06180c100460484833432f8cba0abc195c219006e084a028c32f06560e3a006c05100fe00321c2c2cb20a90e063a182cd066d0de61558fde86ef0ecc8b542bf857e0e2209fc39510d621b47dd88130b9a04fc0b342d5869e0b52027c003009d0d2e1c88d78867b0d0c8da43338c3211c2125c599049505262de814883e30f6c0f841438026050a198c3cb06950c961a7877c83e70df40f9431d86f223e2187c689131d0b661d18fa2810f056c04342d587a63a7a12cd121082108561c284e4841f181c837420d869e360a0f9c38b1a1d06460b9888c831b1f1c0ca4111901609ba063c227211501be41b85c6804b0ec418e401f85b206940d3829b018e06341d391570ce2009400f83ef04a5007e1d3829b22ae01bc00f8111030a07ca088c18b030a24a4499895f123e19c408883bf12aa16142d58175103a24bc7df839d0f39007e037829b034a06841d3825f0156007c8bb83f704ad01be0c8806f14b5064614d81a503420e9c12f808f22ae19c46b2806f1305063616c8015034a068400f829b041a455c1318fb307620ebc497818d142a25c47f88a07015e0854508418d925e0a6c11a82d50342257c4aa818d032224ca106c0c705b224dc10783b512b619c434786910346005400d81a10536257c4a083970b1a1e7410689090fda0f9419f807b0421083e107895a84a71e3c82f420f8ce21a3c3488941053600940d281a7041e0e3c1d78324841f1e44000830f041b0a6c4af83970b1a197c3ce891912120cfc4ba40c784b20b6400a81a50042068400f829b018e058c107820d142a21c445882531032242485288750ce21c1c1318fb3015e27440808ff1140e165c0158e47141a043c50542538b2206940d0844f0986023c7ea89d0841b068c643825300de1e447fc40c785b2031c3c782530419031e16c85f30bde068c0d2801b03420a6c0638c8704a60e9c2a7879104be1b04864818500dd031e12c82d90be617a40d181a50036068400f829b12e20ebc8ab825f01561a6c367829305220f64063425985b20a6c12c833f01d5083e0d0820e84b3068412c820f8762083c4ad425984b2058c1ef8325846a065a12cc3df0be617a40d181a503420a6c10682d5075e455c12f80ab0d360964367829084b30a6c2f985e907be083416a83af22ae06940d0825f01561a6c12c867103460f4c1ec8331064a0e5c1c88d5113d50cc64d6899f13261b942c68d4d10d90836106891a86530f6c1c7418d872a0632192c1a324860b5c4368a3714c63efc2c690ae85af0b5c92142719d9609c4812409d83420eac04e82d48647163c8cf431d8d1e455a12cc1a3034a0962129c3cd0552094a188c395237508363e2912504190c3e1de83b913990c364f983bf13890a5e2c2810882ef16d41da8371034e06847a180bb1f7605dc435833f07ce41141c889e714b61e8417f425987b60a5a12bc1a703420ea417e422187520d3c110419184ae08d40c84257925e) (ReplayFast.packedGroup 6 0x1f0c3c7815b1496137472f813b054610042de899c827716a43c6813a829f1f1c0b9836c827728d451c89e91426160c09d8834829b101c04e413b87fe0ff445788b9109e1fb41b588268017002c211411fa0ea1b92005c00b000a14dc4a940758ce20a5a005c0050a5e150429e85a90b0a1e2c1ff83fd0016172445788b11172213c7df87ed06d60d8c0ac879b0e0e01d42cd84dd09fa03f408f85a90b0a172445783fd07fe1e2c427836b02b222e43f6813b13560f6c0c28827142504ee32d82510fa224e208fc99d13ae06144138a0480eb16141fe83ff0f1616a42e488af109e05644d181851412094432e8a40801725344a484bb127e10044a1400582760a342118421000a16143c683fb064e002c49c858507fe16a42e388b105de13ac38388b90fda110407281ad0dca0cfc03a83f51269002e49c858507fe0ff43c685a923020d8c2e388b11f7e1e6c45c87ed06d612742ef85dd0bb6104c37291630e21001609d8005149e1f0c5254005829a258421184210b520a3409d833b01ca107c002800b088225344a484bd080224fa005c00b0862172c45c87ed00eb0ef4208400b8b96039445882ef080a0ffc2c084ec8013010c9188f1b06ed00161de80e50b520ff400280090b06170c4588883091619c40aa8376801311042e58a2f117210c43f6882713b500161de80e50b5200142208a2f0862276c1a38391104e3aec435886f1f763edc831917302a21cb40868a2d095612f47658a1d1342151c86a40058b0612fc2d4878d0502177c0058009000a17742e38615035a22cc1a290630e7a23d43fb880900ea047c0a7433b8f860a3421084230f4a0e6c2258447067610f2223c26f0b520ffc22385c711620bbc25183770e0e13ac520444b851a11261258028888f16044a6444187fe160417a8030886310c4767880b133510fe4538376887b09bc2d08e8d06ed10ee2dd84dd07ba02744da818321aa10d629685470a0110c62d084dd0e4e03f42a384fc8847108c4b244258f722972211c7b912b90fee1ff83fd02b216ac8c043f189c6048c0798c0c86d31e3c26e82a320e10a361cd8981051a16141b4428d851a25cc3e88984851b0e6c4c083f10b520a344b3813b12fe06b419f8413068a25ac1f6896e87e326343de83658736065a146c78d05030ffc1fe8159230104ee09d891c835b0ffc1fe85c7051a22bc1b28363109d04ee09d8421035a0a041f88939021a04541fd858512c21f0c4ae43fb8b4a10942d289f707aa104c4ef85a507fe0fec2e388af11321c7c3968422884b24d4366893108270e441a3828c87e306b4140836d87360652146c3ff07fa01bc1b5836d23010a060898326835b1084146828107f60ffc2d2850d0fd222cc2e3858507e206b42098185083f1f0c509441393321f2c4d543f188420fec1ff85a50a1a1fa445985c70b0a0fc43d9896087e310842d283fb07fe14343f488b30b8e161409d83f1148a10163e18a4087e310842d283fb07fe14343f488b30b8e1614146891111421fb41f88a65077a0c6c41389fd0d9a27b21f8c4210b4a0fec1ff850d0fd20a3448888a10fda1f0c53083bd0636209c57586cd13d10a361fd83ff0b4a14343f488b3051a0da64c487c313090a061fd83ff0b4a1434450882302b20fc40ba836d05021614769840506d21f1c5324405829a1ecc50b414d8f8e2582014c3b30b4200a4137804302aa105c3068376827710840a684050b0216bc27384ff07360fec20f85531d32104c09d8d24883f053420285810b5e0fec20f813b8b8e0ffc1fd88af11622264177850d027613b220fc41f1d3211ac68d441f88a21154692441380c6460c29544058b0216bc3c683ff07fa4602193c185124106b64d78185142d05360d6839b07fe0fec1fe8327130226344b385a5083e053439688af136a222444c86a70a1a043418380b5096a25ea193c30d064e104c4d9839b14b216942c483ff07f6101420f814d13e21cb445788990a1a043408a8a0107aa108e1a7921a882716241cd83ff07f6104c4d285a5080a05344c888af113214340868115064a265220fc3ff07f61c7c7fb814c882706142c483ff082613b417788b1029a1082209c589080a1e2c1cd83ff07f60ff420f89d313ca0e5c2d28031230222bc45c836b11321fb4209441f8842169420f803088430e6c4ab441f87fe0fec1fe88af1172226442787ed0a1a0dac1b1810d022a04f41f2832513e90c9e1cd83ff07f60ff452a8a65135e169401888af11122264286850b021a1cb418389b5016a1a9c25a8a3c861b1ecc4b241ad87360ffc1fe815907e216c4089830d035a22843f48823064e05d41b688610b02296450787b714a90a061ff83fb05010a167df88131c1e0a1443a43e38b720f8a20cc727100d104e286813d07c910464138930880b0ffc37c870f21390fd61d58f4087e316c4186906d23150fb61628da685030a0444d850c864f16dc1e484c70a660fb20d6c5b102b20ffc1fe8533035a0c9a1f6c81f0fd20c321edca4101fa27a21cdc7cf12b90e1e1cb924286d33b4c0ba83bb14350c9e44d830d87fe0fec089850c861316f448242fb874a42da178c16b2162041a171c17703050b5e58d84bb164d0b5611383730596098422b8378854b0f4c0eb829105ae0e0c19f8d74853f3eec7db827082231c6c1bb840102210a061fe83ff1099)) (q (ReplayFast.packedGroup 6 0xd0411243fd8b0a172444f8fec87f7204c7da43f5836a37dc10b43db8c020e6e38888e906c90dde3c9904e86e31cf4448836485cb235c1b6408185ca237a002c00501010db6002886286d700144404365800a21921b1c0050fb50d0600287e28663001447743238452048218cc6711275031e15580c686231ab43d486270961038e1558227075e0f640ae884916ea38840788295038a03cc6a482c70aee038a186cd4107560b141a78f411d7e050c0d9830b82ee3b1a16ec345150d0b0e1628646856f02ac2b642a58cb632ca11cc72d032331e48c2833082b304c416a41358d6212ec434400d83220032085c16d1369003659d800d0b662c82006c00d0585037e06f810a801b2cdc3e1800c81af0ef41c98805053a205a006cb37001a1ee459d400d800a2ce42c280d7129e2c8409a8aa7001a2be41cb8b3702b22afc15580c7162a20d425d88af116245a48b78fb71f7e1aa43568f8f057242bc37886010bc2212c1504159877a1ac410e8833054a3bf209ac5850742003457c8159162a04d48b788ab097a08e20acc58502b104d615b8abf07422cdc0068af905360ef432e82dd096e12f4584813500371614024801b1df90b761de85850b9245a412888b90d4e14bc3f6861500de1cb419f82730dca2b9a15bc585078e1ac44198efd09760a9625e8b1504732c2409ac4012331003606b800d030a2a3206bc0d7166d042e035813481af1f0c59b87b9166e2c8459d80d7154e2ce48b38a7502162c5441a88af11623edc4098fbf100a113c8528abf011e19c4155856d04722be2085cb3b01ae2a9c53a8b390746459c0068a8d02ba1a4408587d1157e2be41ec82ab063a08e42e484b7097a2c24200865b1656471c7f886b90d6e2b4c4248bca847322c415288b881af035c0c8c7b9166d035e59b8b2116762ce453a84f3162a0e8c3c58157001a2a340858abf07b2035c25b84bd16121f4457c83bd0322196c14d818d1f6e3e3c3d6872d0d4e1bb43388d6506de08e419f885f22620c2c57340d7a2ce29d406b87d115f10a964098fbf0fda3ba4707887519160ea416e8ad2843b12ec358916883230ef48b38a751ee60c4445584e906c5035e1cf916f0b9222c44098fbf01ad042e8b38a75078e2014358890f122a20cc4098fbf110e12f443a8b0902160d8a006c191166a1eec00641599fda227c41a400d9676003455f8d471641024e1e4878d02b23eec7db831910bd003600687c3166d003659d800d1672024c59b8aa70fa22be41d0829b043a16dc1e48355054a35d435383830f5a046448a80b510423b2a0c9c2c5069a35d2049cb3716722cec00682b715a60e740c9809315f236dc10e409381260c3215bc33b15f20e5c0c9815b02de08760598ae683270adc59c821d02e61f140c942b794ea087457c8395053616dc1e482b7154e089c1918ad30f3e1eb435383411dd23b941b88c8b1ad221aa1a0c3c9103a21b476583e5016a0d0414a83d315cd0ade53a8591043a2be41ca829b07921e340ac818d1f763edc15b81d715ce356418c90a502d2217a10eca75043a2ce43e68365166908761e6829b07463c9c553818d043a2b9c1a98f28831b164440888fd01af23ac852400d967600340c680d7167206443e28b34832306340c840d7929e09ac5698af901ae0b0e59a87cf166d035e00285b707920e441f3886b1f6e1eb43d586211f763b2c13a829710ba1c2c38680d6831b1f4459b4093856216141e685b7044e031c6b48b15115e20d4590400d967600340c68b3501261f1459c40938b6e062c57c8e4b072e02cc4358ae707a60b140498180831b2cec0b985c10586063459c42c3966e00142c2826b0b6e0f244a787d115f221740848e3b1c9618044358fbb1f6e3b2c3d587ad0de2188406bc4ab1179003659d8a7506ca2cd459b800d0f922ce2006c00d154e0b4c4a780d715f21f5459b40d7800a16441cf85b707921e340ac8e83021238ec43586790cea05a47dd8fb710be3b4c3d587ad01ae0c6437986210585024e1a7835915ce024c57c436582e6454a1b1c4011655003613585b70792253c1d4833b15f20e541f3886b10da3eec7db88131da63b2c3d68363001a2cd459b87c905563ba459c400d800a21ec7d884ab00190d8e227915d1672163c2c58b1508322caa19dc2a900750c8e1d482271b6e0a9c0da8fd715ce38b404786711aca2ce434c8b15064600ec57c43238b1e0f24191857d22b90c9e1b88180861b062c59a42a3903a243c3268ed30e5a043463c423d8c7608f2140c13308750016002828102c60d92140c7bd12ca1084002858707fe0ff43c681570b5246042a08281144a0a0415183ff07fa108400285a90b0e1e340ab91810a7a28d42008a4085470a0421085a9000a161c1ff83fd23fa22c42e484bb14710a063e88939084216a4002858707fe0ff48fe878d02ae4604140881910da0e541de83e502963ec2146c7230ddd0a0600284210b0e055c1ff83fd0f1a16a42b0423d886e4184034830683e31d2c3a08020835b08b40904155936a13742df8307086a149a0a7c75903e104ee1a3823c800b0e6c0028956801716f404e8182800b00141cd917113090016002800b0276053c29e840480130ecc00485d5087e09ba050c0a1014e007a0a7c53d148904ee005813b061a1094532413b801600144b085370a82053c1d990710f8e) (q (ReplayFast.packedGroup 6 0x5fe2de83af03060df48348260810f06942a68479034a0c148a583bd0b52112c003912d0b821cb43a587ab121e245448b8fbf110e1fb485785c91c9619c425b829b0fae1d9c376831d0b7a0ebc0bf830907061c0413284e3010d0c261d7815b071e358c11386ca834b0c14225914b000e44b42e08309087e0692184c3050896452c003912d0b820c2421fc3bd0b521cb421f87aa889714f4598443f922e1fb44878fbf076b392c85782b9053619c43838464860b17040ca8007225a0ed471b844b076a38dc2a68007225a17042d483050b8e1cb445888b91f7e1fb40d2845d08ce11841de84711c9642bc14d8671087d11c64138ad888c32bdc57f86f9159511760a485bd075e17040c1852904ba149c1be8429082612e40b8804108e106962a6845d02f6153422e846b02920ebc0d2445d829216f41d781830a52475412e837d0852104c0b8808d03650ed62de854d000e44b41d783b5005e16a42e388b90fda12143a783d5242204ac0a485650fba01a42098171088e0bc422e829b08c22bf2242c3b5005e1534003912d060a1cb423cc1490b7a0ebc0ad817f02f214a412e852700d215dc270841305a205c41c78227088d0ed6003912d076a1cb43a7830508972c045a38aef072e0edc1a2806f085f169c59443b58b820c261f8854d075e05fc0bc852904ba01a4209817109d21f5a182c49d0c2a0f0c56e425d8aca244a077c46b032900be5998adb01de2d1c599802f15b5008e1c1889c800f170400384f70045001e2e080070329070634b8689004103ce23c801e800f07045dd80ab0b8216f400386d101ea121421740078382001c5dd85c109e9001e00381c10b7a2eec05588f11a8203cc242818306fa41640d98429060a1052003cbbb0156001c1848bbb0896070471b85c109f211bc337825d22f20ed2003c1c1089638dc5dd852f0a9211bc12e8007076b16f40c183b5093a1cb4246852c84bb09745a344f9977602ac2a68309177613d68bc85bd085d112e0e085bd177602ac22543098da203d4242830888df16142c08b30838317040e080230b82065423780690b822eec27781c109ea1f5c0638433088e1d2c7f144f597761f5c0638401088d11be2e081950b822eec27781c101560ebc2de84f5008213e423784b90ed214b227cc5bd061212e429244f58b822eec27781c101560ebc237844708de16f41138267091a1a5c34481f10a5913be0bc819489db089c5fb41c18b8206542de817f098213dc0e044c1977603cc6a083af02b613d20e0c5c1032a05e40bf81c1177603cc2e081951a8216f40bc82e302fe02ac2cf83af02b6130400084ed0366435c240869109dd13b62e0819502f232245dd80f31a8216f427644c1991206542de8bbb0156153426044f580d213d48628b7488970fc46a0848503060df482c81b3075e0b8c1828c89036a099c3488689019a07c485f8651089513de38e880689eb35045dd80ab0b3e0ebc0ad806903664314240837b04ce1a4434b86890042109c00084ef89a20dfa0e0c8f117760ebc0ad81c105d2358c0f885290a9a12b2276c2e300ce017400b835b1aa2085c06686570ca20c3c56f437f86fe1292275c75b0c810fd61ad83f489d303e41d7815b00d2109c8628b7506f604c41334417882e41a4304860d145509661d785d504b113963ba87830601131e3af876b0601130629485250e9615dc0ad876b09820e0c6b08b0289830ebc0ad847106f7000c6f7430586f60d6c6b041a5834a05c42b3809d037e0c1225ac3c723510c163eb8d3707060c141ba409d82520274862808c834b32241f8812908d6130409583af02b603e40d990c5011a15ec241918d071e0ba40fc8267096a06943eb44b5a32e1e1c25a901c88d7027c23544c18b4245f4343869503e23224202871d0f1e056c13780f903664314046918d232e18c43c344b98aca138c60344b58c9e1954010445d8b7a0f64155818308ba0bc2171c3d905c512be1a2834718a112ae077802e83fb099c0fe826489530ebc0ad8123025205ec0bc809d065a431404f8df2893f13740d28fcc89371b441d7812302520274862809f056a0992247c2d11ac512362719046888f10648298446885f060c055842f0fad122e335830e8913102c0f84485825205e404e8479a18a4162011cbbb032a008c4038d430ebe10b60a490468047201c3c78bbb0b3e16f40ad84dd0da213dc2bf848108fe02740158023085a0c22238cd370fad11be2a4830888cf04a409190c508cd11ae052809c88d31384809852688cf048c1d7809d020e027c0b88567011911861de8e4b07ce0e4463842f1844e0ebc0ad82f11fbe097c0b8804f0aca115c3a7870088af14b422b8526887b089c153843c88bb138c2de81490a5a115e2a691170a023faa226c03504dd112e21681e10c81111e788810688831384382443f814a06dc131443d875e36ba209c09f082510ee64f8c9b0df2315221bc39722dd10d629e806e884b089c155825e8847018c2944421897e14ea20fc6bb11450d0e55a83c515ea02ec09a424184be098c303824084bb2ccc5778adb0686097209acab516022bcc09a8af488330064007810681bf037c1474413814a007a208c307080f3b1c09044058d2a1a1c0104341869a06d4162834112190ffe1aa871d11690d061ba8db31bc208a4079801e85cb18041729186844b) (ReplayFast.packedGroup 6 0x7e480f87868847089c864825f04ca183c34d8667226109561138254884315dc381838e882f2d8c575440f803e104c04644098b0a160c61843ed8a5a1da4292437d972212ac5c2434389c21c0c6b180208033006402f80630a520ca60f887011ac5080e10982110efe1d9c3308651040601ec02f84228407003c87a820280a304948628050861342a43c342ed92161dfc3b3863321be14a2173cb0106860ad41788a8484cf129c13e425d858a1d3c1e9834f24360c0476e908084b304b40928080846f0edc1dc8ab284170084066830e83fb2c7425d8b28834b1ebc0d241cf89ba148c0369114837f1c1c46d41a5861e04ca0a7c4dd0a924842097ca6f097a29c2083c5bb029d00f601e90ce81f32ccc53e8adb1fe22d1a079cad7165e29e47f88b42800f001c88d40ef8a7a2eaa040c0f30146007a03ecb2509762c62034c5ab0b4e2a22020c22b04c9008e3c882270651001e2e0800700d2008c3dc8006804717040ca8023000e16ec2e08747008215343c181eb09a2073c29684e3034a16ec0e7852d0aea15942e084d10f220ebc0ad83ed06fe41aa020c74704ba0df2011c0070f7217040ca80070e8e1e441d7815b07ba048c2358129136a01f42a6877f0f060204863804101f243141c7837b04be082c0114041a18e04ac0918107087a010468b82168103001c03e87830eea1534095846b02461d1c2e080ef0ace230c04e8deb177626d41ee8791075e056c20785e3010101f60038747136a048c1ee85bb0f22056c03e812f061218dc823845311be0bb41738786825f001c4da812908d6048c2e088ed09de465c021809c80fb001c3d98747136a04a4095846b02460f742dd8791075e056c2e080ef0aca159c4618523013a23b431b807d1912237c0df838304ce102401f407d8c6e1d1c3c883af02b60204229807c811714f459740818bce1794168908680fb0ebc0ad808104b21e1a034c2370a921d1c2dd84dd0a4601b40ad87910b3615fc72f86d1075e1ecc097842701de03d401590c5082612040458483032a01a40d38fcd03fa01f2077c3af01de05c2097c5bb09ba148c036815b0f22166c2bf849311da03d46c589b5025d0fb62dd81710aca16540e7852c86fb073c29442598e561bf48428258810318dc1d7815b010210f412c848f21f9020631b8c89007e0202184c46b02920ebc29191970aca05c40bc809d01f2411a12ec7b90e8e05241ee85bb075e097429483070852104c0b88309099e010c171841686130ebc12e81710a52130421642598bda17c487e420b8416085a0e7c9b50a020c1a0d2c46b02d6104c4de814080d301a41ee83af060e002c23584a9045226d436c826480d31a0c34681330d9e26d2003c00700d2047e3e18b44800f001c034811f034a10c43e181cf0b062c620d2c00700d2047c0d283090f86442c0e7c5a90b822c6412c8873110e073c2e443098a5e16848be871d19121a54343866f080a07c4327830586b61e1a0d2c1a5023e001c885856b11721fb403487c304b30ef44138ad6834b047c003910b00d21f0c2e0819507e20ef477e86a7163205ec153822707b238840e2417b964a0874561411f80d201d63e18afc80d3001c03a825900d22c045a38b1d161e2b6c1cb84bf005e13742a48541068e172c45c87ed24863bb454a921115dd01a62e0819504b201d40008007075e056c2de806909ba166c3688549242215fc0d284930e5a03d486a8523025205ec8628433071e17b41684069860a0ef42d4825900ea001c0348b3116362c3421088b90fda11c2034c30504b201d4003912d075e0e5c1be811f0e9e38dc908812b0fba0524337856500d222ac0248413053619c425c8263008205c208fc007225a096418280750cde15ac08f830886fb0e5c1de85a9075e14bc2b586151156012403788b90e5a0a6c338833f0fda1b941848e370256369c19c806707060b2c209826486132b9406d8ac8860b17040ca82590b52001c8968af300ea2bc425f85c911623efc23084dd0a92166c57f8acb073a1e6c38384fd0f3a19c457e83af242205ac1bc82b484b301d40038e5f04b10bc61a783ec829b2a2c37c8a8280eb001c89685c100ea05345808b1d032a2d1c26e854d24222ca457785a705e105362e0814d03290bc637290751069053603a8e5f0da213742a68007225a17042de9211034a1cb486a81490a4611ac0a6817902f6109c3eb809d0906196c24d81a70ce21b3c8008787067e0ad41de880316362c9c10e8ac4856b2bcc57a84b5156a12ec12141a5a25a06941de9173122e1fb423886e5104e2b220d2c5a915e62b7457a83c3092220d203ac5c1060a021c03a819482ff2c4c25d8b1e810f14f459940758b7a0c14225914b0a9a0ebc1de81a5010e1d3c71b83d5242204ac0a485650fba01a420984b902e20044020822705e2099c14d8074810f0694182914b08961534003912d0b82021c0bf87d70cb6094425b8309077a16a4435886d1f6e3efc3d690af0d4e19c415a86ec8613094425b85c10fae05241de85a90b7a0e5c003912d075e056c72583e505360cfc3c387070dfa363c47e8fb70f5a1a9c376868d0e5617b4234846b02f6013c2128e5a82ff0694182914b077a16a42258007225a170439687ab121e245448b8fbf110e1fb485785c91c9619c425b829b0fae1d9c376831d0e9605fc196817b0611))))) (q (q (q (ReplayFast.packedGroup 6 0x242c2e080cd061e07c40208081002610542a484612006014a020c06b0a52152425640178032001c15983a7002e0d440a08211043206dc3b382590671005e2208019000e170402080170ca2170400380190882010400b87bd019a0acc233807b00c60d7200bc2b3074e005c10387730ece028c1ba40178f7a033418782b30426119c0da807b002e11a45dd8419091215240d387868083001c15984410432194400382b308821ef40668219042206e43b381b50b8213440f580190efe11e48c7818f1776039458580410a820272020c5410191006602e80cb000e0acc1d3801906a20f2c02e85c101d208ac03c8077105a063c1c28265008207b412f8383071601443a7833680830acc1d38351079601dc1c2812d048206e41038041019a109c01042659ac60b2c2074041874e1edc3ac804107e617ac34d82648483084c13182410ca61012115c0e9000e0acc1d380190456077c0ee81ed03aa129c02e8069236e001c00c835107960acc1d387c7225a01ec2e4849b168a22bc1c18181152108ae074800700320d4415983a702831d3c1f9833909364232096c755204d03a600382b300320d4402e85c1025a0504074842c83ab08ac36240e983ba077c15983a706a20f2c00181b9036e03a40288491059e0e3c01082cb081e063a0a0c019025a077400382b3074e17040ea81ef0f8e0e14120412d800e0acc00c835100ba084410c81b9036e04b2020c5bb1b161d64020848f067104b600383a7079617043b3833507e60ce4165848f025a063c132840f0f8e1a6a00cc05d000e050400c8dc51b920f4403e87c7231e44b42e488af15222bac6fd8b4480330504220805d000e0acc1d385c1003201dc1f7882d031e092406682d10a9a198410181b9036a41a42cd835d087e14a43af8329003a00521aec74b0c810b460a084550033050400385c107de20b4124805d00d246dc220800705660e9c3e38203225a12d40dc81b50b9201ec00c88af0a5e15247db802f06fa201459242498f7a001a0a0c1410492001c2e084cf12160bb4246854708e509260a0820f8882001c1598faa8283050400382ed03ab40a462b4141800e11041599029042103267b88f2c813b2ac454091bf1565017600382b3074e17041ae8185013a05e402e874f110a369c88183830596133c03e8011219e040412f80af83da050202ec5c1000e027415983a7079e06143e3815d00ba004c00890cf04ca097c2188fd703aa013a02ec09d06ba0acc11480c900ba019c2358fab04221dfc3b386510cae06d423c409d85660e9c1e7835d030a1f1c2de815d030638dc091812904920274057820f0d3617c42f58d6305a206d4803900e815f16f40c181290246431471b815d063a0994130838f036a1c0c2098549015d02761e785bd030604a40918e3705660e9c1ae818502ba148428b845d041e1a6c2f885eb0cd2358c219809d05a21984826842088bb0f3c2de81830a2e04a409190c51c6e0acc1d3835d02ba0c7413081b9036a48b422e42498f8e0d7415983a7036e12d4176900718ae178c0198248896b06dc108846700660902259c5a709650b6e1ab8878845708ac69342cf87960dda166c2db237905660f1815901d20e3a0eac1d505a1033e1e682a9074e41cc45b80cf03c60e1201ec2a9044e0e9c01e41e5879a0aa41d390730146060c09482ce82b30b340f2815889531e442894133861e04cc1e84041a2aa0102253c5bb1b15126e0db8dd083eb07040fa405f830a032a01cc03900be01ea213c42709d5010602086c480bf017c0318904891f04b41c2434384b20d0a007c2b3001e06dc2474493856606145dd90f5200643840358f4689230e0c11583370eaa0082247cc570422194c803434386720cdc16581dd010106962dd83ef05660e9c62b821910f206e446081a503c207241a1448da0d2315a210c4270a36396c00180ae814702a405144139f861084291408d87de0acc1d38469031e08a404685bd1fae15ec7e19196870b38dc0c7841302d604941c240a3814602ac23441f5a18a07d2242c4e3218a1082057c5a3015e43348e444579186115a01ec56d007a09821a1c3430a59004e00e801320a6002a23cc3a702ba16f41e783430a4e489c291446b80ce017410c4467836e084a225c00318ad09b62e080070f8e09b403c8077074e0acc1ae844b0cc2118410981b5037203a406590530b7a0f3c86283290842149a136c2b306ba112c33088790432086c03381b908c21d3c1e5826d0702119c395445d874e16f41e7818302460ca4862917f0f0d112e0bc818e88830fdc00342cf844e13b40679059036e0b3c00f437584c6097c0e0838308810c260c783ef1c85079e159835d074e017c863807b036e3f44109825f0d2e079c1ba818f0b7a445c22e84dd0611082e3e887bd08961d9c32b8651041613840c7817921e1112e225818e88d3063c1f7800a849309241314467831e05e486a446192164364294445d8b7a079c88b852288a701748fb444b85660e9c1ae83cf02f216f40ae88790432019c0649117045214943ee842086fb172c4578fbb06fa16ac83f8c01181e12ac60b437d86fa2e32207c22b003e120c207443fa00640147238d63034d10c6132860f04bd10b6330821a8853078c0969102884b2ecc880841683f30f34154822702b60e9c64385cf04be09940b881ef009e) (ReplayFast.packedGroup 6 0x2baa008c011002e001c04680a30f8630ba051c0a301521f0c66140a981ae2a82051c7c319a90236046809d8f862b0a046c583000e004400b8089011a16a42e488b90fda017c3e18bf8811b1f0c67040898b06169c10e883511721fb4557805f8772017a031c393053a45ba02fc29d1d050046008911a802f2bd403190ff002e022402f8c1a8113001c2d3806301032bfc1fe8a9c802f169c03190ff0f7217244578889002e00ec64e406b807a005a02fc05f194101a68af868b1c4a2f7a01dc5bd1b1638dc353803a80c71f0c88d80070022170406684cf1946307c15d806320123e22008c3b30b7a057400780171b1600f471b80110112436c88e844704dd019e04a816480c71ac4657405f878e090a02ec3930355014633b836a809f175c402403b816a12ca019c585086d005e007801700c200ec11b807d0f861ee416b805f03f9005e00b800f016a00cc5798af5153a2ad456e85a707fa0efc57f81350f6a2bf2019c237009e1ee43e1912d207601447c98063228a197410e85a700662b1454b852f10ed013e804804f0f662c942d38b190b0605ec83c8393155d00ee033806080532ab43728a9a802f170400b84cd0a9a00a437384b70f721f0c00780330076065a019d12d228a0ad4128805c802f17040cb85c1032a00a43dc87c3001e00cc16b81fd00c2005c02f80679f2612ec031cabb053a2a8a02fc2971c96018c43584bb1f6e201455c4033806600a43e1912d0f72003c01d91450cba16a400b82b51066172481d86a711621bb47df86710f3a0176556829d158900ee007805f00760172019c0290f721f0c007829b00660b5c0fe85a9002e018414b8e4b10d63edc3d6806309761ac455c4063962219ec551406195e612ec57a4033853600a43dc87c3001e00cc2a680610077137429c803b16522abc58e8b470b4e0ff2030c02905361ee43e1805da25a003c02e82e7046e40ec028d07922de10ba019c00f00521ba436c86e3053616f43dc87c300a207fc0198ed704d219bc02f8f231f363e747cf80b9035d0146014829b0f721f0c028805f8a9214bc896800f0b9622e43f6805d05ce08dc81d83e680bb00ec017405180521ba436c86e3001e0a6c3dc87c300ba19bc02884dd0a7200ee896803b056901767cd8f191e5a3e747cf8333118e1b1c3b08f7903d2242c134866d1f2d00e624182308067152401c4029a23600cc2e0800f00ba1f5c030807d00be11242a682ed03ee37243c384fb005101862e0854d099e003c03e805f12160bb4239405d801e1ecc027c5c1099e0aec03e804e8067170488d8195236e003c03187b300ba00cc03d806100bd017603187b300ba03348db85c1099e003c15d900900be3c547c08f8905da08142228f8480c746dc2e084cf001e0aec027405da36e003c485805d00bf03342e084cf057640247958f6f1f1209ec561405d860e034409488ec806700cc2264053842647c410c404f8d42402409c8f86807704dc8b74035844e0562007c0070fa2001c00782a9007600d201ec12b0eb2055201ac03509ba001c00783cd0552089c1d385c10f8e152401e83530e9e4844214882d031e0ddc2cd80cf2192108c2b68171038219443b2403d806a152400387bd001e170401e80530b2e0f341548227074e0fdc416818f177602ac49581f904be3fa442d804e80a700f401a8549000e1ef40078069002601f42e488af1f761f1c2e083f7031e166c0fc86a7084a105c8ca403d8b7a057401a84dd000e003c1e682a90b8200f42cb848b03ca122422b403d800e003c01a83f70b7a06140ae87c70f7a13741e682a9044e0e9c2e084cf00fa014c8398c8708ae00f4461849f0ad20e3c380901f1f8e02bc27640539fce3fa42d683cd044e0e9c2b688d51f8e438a01ac007001e0aa401d8007001e0f3415482270f7a1f1c237802f0b52014c01a808b0b8d014e00387c7030a03ca01ac8af116235a47df803480a3150458740199f7e006200bc3c3002d01063588ace806b0534549400f800e1f4400740199df20fea00bc3c71565004e3e3912c801f001c00c800f002e004c00780070a9a017c1364013801e00640038013002f0acc1d383cb06a2032c3a781791b4e0ce41c083830596019c0ef903503e9004e0098453001d004e00383ef001e0acc1d3801300ce242c20d82ed0392315c16d81b7090a005c2de80ca802f23741f64013800e0fdc00780190566170410c877f00be082a007c019000e005c00783cb06a2004c03c874f0685004e00c8017001e001c1a883cb0cc21d3c62b81b70685003e00b8019000e1704007807700f200d4040801d07de11a40098bbb200615342304035802e003c00c80070b8201e403b808109c6057c00e82b3074e0fdc1f780a308d2004c5dd900301ba358c2a682030372013c0f885290a4e116c2b1400f8032005c00385c1006a0104066830f07ee003c48582ed0a9a315c0dc80a3080207c404684930a5101061f783f712160acc1d385bb153e23040d281e10cb207bc0ea8132806b083c00bc019000e170400b80411c6e0774028807b031e00d45dd405185660e9c1a883cb03be1d3c1a180a9036e086c3b983748083005c00c800705660e9c2e08441008207b40fd806100f6028c81a8fd1006a0e0c34c8bbb05fa0c240f3854901e5010600b82ed0492005c00c800718ae06e40db800707de)) (q (ReplayFast.packedGroup 6 0x1141628c89027e10a470b8021024a068c73581c3003e0bfc11680dc826f0e4c1c88bc680530eec16e40138052004464e87c30052004464e802900c200a40088007020e014463b841f19420f0c2d490ff193e003c5ed80d50b922d8c8bd88b10d4e1cb47df91a50e0e04ac21d83f100260304061817703660d6c68e412b8b7a0f6426e859b0a92391c2918149039e03ec916801502ee1e1c11690d2820f1704014819481ab00a488d4097872a161c2d583bb012e171c0378137103500f61de88b11172204c3f68fb119160f9c1a2814b19062f5c475804880770d1462340298fa2004458c401386b60abc06a40118022004c03e84bb000e1ed43df8107035e2c9c57181c500c1004e008800700261ecc3de8029007600f459285a7039100f645186a70f66003c01e80b517f2169c0aa80f2807b003c71b8bf90b4e03cc45c87ed03a900ee57a85a7007900a63dc8011805201f401481fd0022004c01481af072600ec1c984bb15c60d14776886d1f7e3fb43e182d68077160c1de85a9097604ac0a082f10e9e153456790d5068e10d40bf402980522d1401480110b0616a42e488b90fda00ec0d3839308da07761a28aea834f00a40d341d595d61b945ff41a7801e2aaa01dc0290022004c2c180070256069c1c9803a834f160c2d485c911721fb406c800f05e22f3a014c007002600443e1800f034e00a45578b4715de071633d90ea805340ec2c185a90b9222c445c8fbf0fda00a42368fed068a2bb20d3c00f2076160c09581a7007716a487985c90e5a22e43f6846d067e4682008c01100fa004c008803b030a2bf201dc03b01a317043e38196812b034414386da8077004401d85c10fae0614009403b8022003c09c81c5039216a404a803b168d07261fe8b42838b299c5568aaf0b52095a008c0110fa20182008c01300221f0c0c28b01030a16a401e40d587b20a548fd83831d12002a008c7c3001e03543e88010825b299c2618a9881ab004c00380518256222a019c5c122e1005e1a8823a8023160c27f8011002e139c019812d0b5211dc07983fd115e22c44db8bd516a63edc44488131f7e47f45b183c322be1eac1888e0f0f3a1bd435480d500a1070615786b91d4d004e43f801303722a42009c1b900fa06e45a281b9000e17040ca85830b5617247d380128373170473741a5960e2bfa0a2c3d3216d04fe1a78e14825b2f745b387c309e63292054c34f0151025e1ca813f025a490c4088145012d04fe7d88395025a052c9214013915e3eec83f8aea800f04fc55c81a50026001a0d2c13f000e069403e81b90f7a33520dcc3c710661ac4661413f827e069403e41b7830a2a420d7c4bb001e2a8a01dc583007504fe0d2813f000e06bc3de8b44835f003c2c185a90b9222c47df81ab96863fb455541a7968e2abc21783fc834b1f4400341658b9622c4409816482f72a6c43b8aec82cb1a2c43b8a7a82bf2d1c7f68aae82b31ac45d44155915e2224074414d8c8e2d3a0a0c4bf09762c1209fc7c7000d025653e8095155d04f61c9839717e504de09e8d04826b0ebc1a041338b060872096c587027d03ce2c18834809b009c02640e9897612ca06ec2f706f503461e582fa819f003c00640cd87a60bca022c3d3008902fe1d180be800b180400240cb87b20712054c3a9041901a61dc83bd158d018e2c2839700dd001e0318069000e2c4400780a90f722c6205cc397072a2dc2054cab9015207f2044c53d1969018e0448007097601a40078abb164e018c551401b872e22ac14d801a8113001c25d87c3164902061a3839100dd01ae1d18443116101a6030800680cf160c2c08cca80330ea44098c8b1c523ec419f834501ca00645cc8f410e462eb201ec00f0079018e1dc80ca807b02045794007800e223201dc3fd1fda19ec2af827880672f8c5b684f31941005e87f8c9f19622dac5f085a911e5004687f8011002e16a42e488b1102600cc5a983fd16c900ce11a80691935004664f8cb116d632a45f085a90021005e5b68235195500462c18066800f004400b803b007a001c6198c3108120ef42d485c911721fb441386e518060bc460540078772001c6638cc5006616a42c2829b053a17245f688b111723efc3f690af1b1e209c338870708ca3192003c5a7000e018c2e4858517e6035c66b4063915e22e47db87ed100a017c5fa403d8076004400b80631862102461485a70b9222e43f686e5181600f461584ab05e2300a031c03b0022005c00380630f72330a031c5a700d616141cb806280d7169c1dc85bd17e60e4c14e805f20f221ac3a380d10ab243a444486a709ba15247b584b080c70ee483c829d0f722fc201dc011002e001c01d806300d62ef461c8c370b520ff2035c5830b4e20d445c87ed00d60e5c1fe86e517862edc1de90f3104e0f941ea812b0e5a287c5da406b988203341de882705e23012031c5830112018c06785c90b522ca2031cce300c62fea01dc007002e00440358abb0b06169c41a88af117222243f6803b019a0ff405c40cd9782305c057c3931b2d01ae0038017002202bc06680cf0b9614f40358b1e819f22c47df8fed154503363dc8cde815f40ec05740cb853a19ec14b405189b60142064c3a9003102e63728bb6815f0ee42c185a7106a41e445788b9053a22243f6803b07ca0d143dc8bd881470d14626408d8dca) (q (ReplayFast.packedGroup 6 0xa941a440d5877a16a483b856b009222c440988ea816b00d43e88af2815f1e341e391b110ce1cbc399813e814b0374116801e81470d3c161408d96e601ac5a4406185560f541d7815d044e0182033c3a902ba0f541a782c51e823b7417f8d631ac20374075814a806b001c01a80670f7200342c1813711623efc3d981aa80cf160c003806710e6221c09b800c80cf001c01a80af01aa019c3dc87b3075e056c2c185c1001a169429b85c7115e2224267807d0266089c011808d0256029409a829b025a02d406180c119be03a43538e07136a21043af8f91087a450c0514135875e056c011822707ba1e447d78c4f1a9210f41538177025902964528aea811b04ac046409f814a027c09082e282671ecc0998c3d0b06169429b85c7117204d404641338f661e445a18133011904de2d2819a826b1e443f68ac302670ee4413813515ad04b61ee80df060d049607280fb01ea054408682e280cf019c44640d580ce446a057c03500ce01ce3dc8afc80cf1ef401a404f845a051201ac067009e160c003803500e600342d285370b8e22e43f68aaf015e2bba054c53700dd01ce2c180d50152003457785a50a6e0d1408a85c700de22bc459836110aa418c190815302a2071c03980e507e9035605484af0b0600342d2853700de0e4456d403581aa019c0278583000e00d409283ab026600342d285370b8e22bc4588fbb1f7e462c54a815f0f1e2434116812c826700d42c1800d0b4a14dc2e388b90fda2abc02f8ac6824b001c027806701aa00d42c1800d0b4a14dc2e388af11723eec3f6918b024a2b1c54a8119168904961dc805f104e2f4a01ac583075e00342d285370b8e22c417780350d9a2ccc079c2c5069a06d417e8e730ef500d600685830b4a14dc2e388af1f76462c4588fbf024a2a5456d839101e62d1c5a2868f006903ce3ce80f31689049600685830b4a14dc2e388b90fda2b6c034882681530edc577409d858a0f540ae825304520ea46b180a880cf019c0278583026e02cc29b86150ad61cdc04e8155024902762c185370ad622e43f688b11f7e1854396813300be3fb4066809d158904ce2c185370c2a1cb409980cd152d04ce0998aa2827f1cfc1b24137809e160c0038137027e003429b86150e6e05563e18aea827f04dc1ff8066826f013c2c18007026e04fc00685370c2a1cdc575413f809e04dc0338583000e003409f8b4282970c8c442413780ce013c2c18007001a14dc30a856b0e6e22c445c8fbf0fda04dc1da8aec82833efc1cb82b90f3a01bc3838671067e1c2209bc00d0b0614dc0358141026e04fc54980e3158904fe1628537027d04de2c1856b11623efc1de85a902662c9c16281368283160c2b588b1077a16a40a0413f8ad622c41de85a9027d05061628813075204fc53d834f1f6206d46b8413f9f7e04de1cb82b900de1c1c19f877a81e719c401a4067809e001c03380f30f862b5a079c3bd0b52160c1a3839101b201bc4398537110e03cc3e18cdc826314243884067809e160c003800d0a6e15ac45c87ed01b222c47df86150e661cbc1de8471125a0e5c45580491fda19cc33b836310860a840998ace809f019c580804f00ce2bf2096c2c5069a3a24090862282330d5415781d7065e088408c81ad1ef9013e027800700ce003465685830a6e171c4588fbf0f860692027c00700ce32b406a804f15f904ae21e822104a9013e003804f0019018601a83770d1a04c40788dcc809f1f0c2c1806b0a6e2a1457f80611596038c55a804f15e901862c1806b150a14dc19e839d15ba018457a804f156a00d42e1867108b100d6155822707aa0ebc0ad837904c20c7404f8035071e0a3c06182d481ab446c033c0670fa22d12033c0d500cd049645788b11f6e3efc18d8a9b1fda2bb2083c73706290356003800d0b0601ac3e881b680cf1f1c03380b30a6e16a42c185c711623efc06a810714ce3fb453d41079026118c3458aac81ab02cc2c185a90a6e171c4578fb70636019c2c185c71162204c0bd8165025a299c2658aac80cf1f1c3e880b301aa2d0c0338a7881ab02cc2d485370b06170c4578fb706361f4457580b30fa20e9c2d485370b06170c4588a790b8a0d4c5a182c315ad02ce003800c81530d3c38e8d611dba03ac090921a809f160c25d804e80d70f2441e406780d6043a01dc3c51079004e1de8011072e3564049816921490046435818d1d05003e0b7838d0151001e00880070026003c01d85bb0f66107c4518747027a1a9c03e814b15d60d141db8eed10e6221c2e580670a5e156487480b309ba3daa059c13d07ca21ac4398889110e019c2aa858509623312033c5c90b4e330a01dc00f00260354008814b025600ec0598125020e0e4c0338cd4820f003c5f840678b52019c08341258f8600ea059c3b30f1e056c72f87c3049641c409b860d0d3e19a427885bd01660492083c13f02fd00ee008800f002604f40a5803b21d204ac58e81550b52050201dc1070022004c0a5803b02570ef41db8c84807700440a58b1d0026004406a8e5f0076003c09e83e510da3efc4358fb7000e16a48b987ad0e5a1a9c095870705722c6a0bfc06f02ab0d14570414b800e0144083414180de14f458940b395d602cc5d0413f8a7a332a092c125174a32142d582dc80770d1c01d4125877a0eec5d240458e9e0f4c0ad83ab069e) (ReplayFast.packedGroup 6 0x383c3cd86790122039c378836506da1d1423e91808153161c1e38efd0d5e1aac8d8872f164e02a42d485870b8e22c47df8efd0f1a055c1d180490f36067417240af8fa2329a054c3c70f1a087c1cf858702ae14c477e91b1009222bc45888b90d561cdc33c885f1026067405780d302cd0276206840b0501025e2a085c6810710045ab4069a21203dc07091c280bf1c8c26f80f709ca470a02ac5a9085d010658f8aa501ae2cca00dc01b07be057402083d500aa2d0c56b8ac30f1e1ecc1a782c5075a1c7404e80190732402455586710726017c41f824c80ab1f0c3dc8069158a2b645a382f1001a14dc04186cd08de0152041d16700ab3bf43588b268083006c0208b4315ae2b0c01184f70f662aac5a280d7164901063e18ac515da01043dc8b46808300f40678aad01ae2c9a00dc05500362b0c1cb858507722b5c178800d0b4a04dc29b88b120ee3efc72b80970571006e0118055072e16142e087b900822b1c0348ab1124e0d3c178800d026e14dc4588049093a3bf47df872d0e661cbc33182b90e0e180432e836300361e1c47184c90261010602a87b90046121c2c283b901062b6c0548a99019e14dc0208efc81530ee4090408387721ee41cb858505e200342d281370a6e22bc45890771f6e3efc14e82b90e0e019c55788051545015602a8aeb00aa041c1ef80a9001a033c15d900901061e9468b874715861b941db8345100616141608601015221b41cb878b06b639547b68f7f033a072c18b86f10ff2088c198408387be1e5c05b40558f723e3402a810715660e5c2c2812b0b4a04dc29b88b120ee3efc14e808305722a6c33881be8257008c24380cf15de2a6c090c05f053a21ac4398275052e3edc4438120810f303c2008c0880ab1ee40838055076e0e5c2c283450dca200c160886b10e618043838fb7110e2b1c2d491c51d7645cc13e852f0a821884331872d0de20c14388865b11c6271c1b14055820e0edc2c28023068a1b942438803058221ac4398fb7110e04842c286e510e6221c09b800d10da0d1401183b7010e29f402a8b330b2e02fa043c5850dca21cc4438137001a0edc1a28e5f010e10bc03141218c0216142d4880522e615ac2e4827d0de2150438888e7111e1312083cac9020e0d141db83970b0a200c77682c110d621cc7db88870b0a04dc0678ab1076e04845e9880517910486300867515b616a406b87ad22e609f435786f10e22238c4ee8362820f1ee456b40a9868a16941db83970b0a02a2074c8131e250356487881d04e102e62de8368816b40ac1c340578746015a04fcd550f3500d608683e2804700643d98019006a008c3dc8cd2804700d400c8023000e0034059809f0b0a04dc45c87ed0dca041a04fc7b915d501be2e087bd032d008e00c87b3000e02cc00c80b901d2008c00685370b4a0eac3c8890d0d9a00d4874806f01aa1d2430980b5136a0a24804813d024241da037c0b3003200d4083402380321ecc05980e90172006401a8007001a1ee403788b111723efc3f681070046334c041c585215d008e3dc813300460d1c0958082804719c41f4829b027216fc0ad83af00463f7c165809e826731a44138121877230ba083c7b9193903a6059888c80df01bc09b40d58f72006205cc0b3223502d63a489b50c2618e4162815d07ae1e4446f40b38f7a006201ec5370b520f0c39b803d0aae127204bc70700cd006600c8035163101be2c28cd280331f0c8968018807b0c6c08a810680331f0c00c80351639006601e8019006a001c04b83ab0166003429b81370c2a22c445c873705de3efc3f6806f19061b34666811901e62fcc02f8c3080df185439683bd0b5200d41cb88ab057201bc383833f02fe0eac1ef815b07aa0b1444280671e823b7417f812101ba08b47c940b3812e0ef41ef8035000e02cc29b806b026e185477e8ba311621cb439b86a7072e22ac7df8b9500920a6c15c834f0ce21c1c139846514fd02ce1de85a9199e2e7c1cb82dd19020d3c3668cc90a7a00c48778c91115e0a6c7948c2c812f0ef401a8007012e02cc29b81370c2a3bf445888b90e5e1ccc39b8fbf0fda036463589d9188e0ae485786010cc60d8c08c88d31806017c33f4097801a01ac09b8b9311721fb406c403d806a00f43e88ca0807b00f400c408d8a6e135c17a8136807b00d4003800d026e22bc7db831b00d600f463b8185172900f6035808d023204dc0c288af1f6e00f2046c7d1173500f660d88051931006600c87c3225d00660038035016a1f0c05c801916de2dcc0468b710b4a14dc09b83bd0c2a012445588b1117201bc39b867105363efc3f6834716c21e6c5af8707023211945ac805f16a9006605c809701d204dc45888b910261fb471484c31b2e00645d28c6d190a04d45fa805f023230ca00cc0b9026e22e43f68d971162204c2618e291f7e14dc2d283bd0c2a41dc77e872f0e660a6c099801901aa320c0a0803c81ab3efc1de8efd026604d406a8bf300be046461840d5877a3bf402480d50f36198c4dd83da826b019c1d487230146333200cc0971746006406a8b7e8267276463580490f36198c1ed40e99462334466785a9077a019413380e919020d1437282c11d760dbc43586010cc63edc8b987310e6a0e6a074c06518ce16a41338cc90e460ef404b8b9f00ce2fbc0088fb722e61cb406a852f0a82)))) (q (q (ReplayFast.packedGroup 6 0xd6c2e081971a821c74169803b028605dc763914300b6154c14d87e101ca014c228814c80a7043401bc53715d600f405f8cae80170b4c01d85c100161ef40cb8037009b35041d5879107b2030406181b302a635b4263828b136900de169803b0b82002c3de819700b60c1c0368ec7001a35041d58163090e05cc29b835b006e014c74a84d103d63e447968f971f063c640a38f3d02d606cc79181d9009a01fc7bc841d11f5014e02d830707b20eac0ae8791025a0e3c70b859f0b7e014c6ec810501c212840b840538cc20d6c7d588e10512042a01bc35b07b205743c8812d071e0c1c420855309ca0a240828faa80170b4c01d85c1006e06146a087d70e3a01cc2e08037030a1f5c2cf917d0d0a014c38e8d41001613fc2a982d300760f64763835b22862e9c0ec808501060732042c2190ca21b02041c1fb040e020a039c0c101860d6c8a1405385a600ec2e080530182030c01b81851a8206cc3eb8d6d06b61f82029c2d30076170401b81851a823b1c3eb835b0e3a450c0ec80771f5500de00585c1032e1f1c2d2809080171704169803b001a016c0cb8359074a0214000800b0ece00dc06191ad010d00de042800b0ece1d7c169803b001a016c2e0819706b20f647218129095a370462b400b8b820b4c01d800d00b6065c1ac800b018605e401b8529222e4074029403785a600ec06180010b82065c1ac83a50eea1dfc01b8086801700042e082d30076003402d819706b232242de83d902ba390c094800b00e61e1c328865703e60084147829508fe07bc47684d10606148c89b856506fd01ce1ac83a519121c843b9805303b62e2c17591ad18ad002e00682d300760f6472181290b82016c0cb83590a5e1dd43bf800b006f01ec01b8dbc80170034169803b07b2170402d81970f8e033c62b81bb001601cc04781eb02c902162e082d30076003402d819706b20e941ec815d0a9a198404280c10186048403c81771ada052470b875f1ca207c2042c661001a15342e082d30076016c0cb83590b7a0f640ae8e430246057c3af85210a3a021403c800b020608b46c38302810b315c2398003092e02120afc00d05a600ec1ec86610a9a016c2e081970f8e2de41ac83a51912033c6a287870e0e057c03c800b00e647ec04786a702d214f45a28b7702ce204440c8fb71212093c43a83c3191d05a65a285a90166171a0b3d1a3089e2ff20b2c5cb016702cc458415f87b2057462b813d000605668088b8a82ab07041d58155051e0a5435b90b30e5206220aac38300ea07ca0a9cd4121f505460ff82091b2504fe0be8215027e02f20a6c1d900ee01c20a5c34d1ef904fe0ae86fa8167204c8b380b314f104b61c182c5025904f60ed86530431037e1c180de817702ec593412186ae0e9422580868167113c8d18aac813b13740ae8597095211fc04e408d8902002a043c0c301820f640ae821b04320a1c0dd8c1c810733fc147406d80da0482039c22d20b1016e1ec83f11a8205dc763800a8077021c29b80730106006c3e3808d007616142c080b30796016c3de828d027d02ce01d85850f8e1ef43e88c8f007a33b2046c0730036020c043814b0fa21ef416287c706b214dc1d284ff011a0a343668191027a1cb409b8bb123620534458408d858a008c3e38359074a13fc0598137176222c4323808d16960b141ac8d6107960e940ad8bbb1ac603ac0c8408d975604dc4588fbf170602348d2414b80e6006c04387bd0fa205065cb803d176502fe1a2880f1f5d016e07283c50b4a13fc01d81130aae016c269833f0e5a486c8c29048810f00340a080730106006c3e88086817712f458640878f8e17040c787bd1cbe021c05d853d017d02ee1e2925301762c920a0c0730106006c3e887c70f7a05042e0818f1cbe2ecc07781590cf905060598e5f027904fe09f8cda810f16142c08087027f351c674413d8b0a161c5a641398a9a351209ac5850b02339205fccd91a8e339a059c5850b022eb2043c5850b02336a041cab1003601cc3e887c70f7a2e3c09c81350a7a150429b80b30f8e04e461e83a5001a30fc04180870546028c5ad40838a7a150415e881d1876165c05f8082826b30f42c285ab0b8e04d445888af06b20e941e582c5014606045ae4139827204f429b853d001a397c61d413d8b0a0f042d585850b8e22bc7dd8c3f07921274769872d021a31e460a41398f8e2b1209ac58507823052039c88d0037006c0398ac280371f44039801b156904ce0ef851082570614565407380e604ac56b413184320cac846412b803601cc3e88aca824308f489d89b480eb06f4899407380ea1ef40394091968629e41338b2e80e701d400d807280eb024400d8074811305e4884407580ea1f1c044407580ea0226090812b078e29b40988e5f1dfe2bdc0448af48263003457f85850a6e0f1c77e86b115e902362c287071e820394046412b960204860c287d114f1034e3e88b7c816f074c2e340918036024400c85a7016e034c3588805122a221c1e3858704fa3bf42a081078fa203de57b80e788022bc2069c7d1160102de5a283c70d62201448a88870b4e161c13e8833165e02be20081ea8123006400d8b250f8602bc24380910a7a150458f80a988022c12048c3c70b521e342c381571dfa46c42e386ab0d5e22c44098fbf0152033c4a28b2715460e8c0248267089e) (ReplayFast.packedGroup 6 0x2a440289170fda036407340598b0a016457f80d7155901de3e1806880e301d401b80190a6e04dc2e585850f86100405d403380d200fc029801b078e16a401b8071019e01d413e803280eb22bc45c8fb70fda201406c8af480e314dc3e1804c80d301a4029818500e101a601f83c700a6006c53c806907120fac1274071807e0f1c029801b00d2093c48b87ed01b22bf2037ca7b095629ca026c04d08de0202034c6b1164900fe029801b00d200fc03780558b0a00dc00c805514fa0e2440984011162025c587406f80a601bc00d403f80a606140348053003601c401b80191602015401f80738a821004587407180a6006c034806f895600dc599406d830a014a034c037168e00dc08f405f806e2a52029c1b91522014c56140598b0a2c9a029c047009f351c5924047968a00de3dc800515ae01bc3dc804f10fe16fc0ad8791004612ac5978037001a08cc240809c806f011c029804f10fe0d1c2558b2f004616142df839105a61ef42e08537026e22c445988b91f7e418c3f6879b07d21c1c80481250802002c36e84d104d200dc3c182cc80a71ee40678047009e16142d2839100460d1c29b8137177602ac03188b1117203941b388511f7e1fb4170879d07d206a4338829b04c5013e3d98b42809b2bfc025c4ab15ed011e3dc87bd15f901065bd82bf19d500fe1a383b900c500f6022825c807700ec79082471e3d00ee7b485191f1500e61b98170806f3cf416f8fa08067010457b4031864e028a005c0af00f900260b0804e800b00242e08195000a0b4c19d803a800b00dc3e88023001222340028033007a0024005800d0a6e044c5a1858500d620f409b83c106be22bc4588aeb11323efc36687bd0f36339c383847b04721bba005c033000a00f4169803b1cbe011409a8aeb01160f02002c5c1001206540198d41007a0024169803b17622e0c2c28005175e04dc457889900161ef40a040058742161400489a706b2121c169803b0b821ef472f8045176603bc5d58b970b5200c402483c3116219c433c86751dfa12747df86a70c421cb463780050e0e20c4464803f021a0c4c18f80390c8a07647a6877f1ee900e6169803b0b8200e201fc04506b209ac1568039008e07640e88293118611ac3bf8f4880730ab41ac814319120f346a0859f0142450c116848100720a4425281db09a204e4010400b8b4a0f341ac83ab02b60b143668e171756068c377800b02860644116801f0e5a36a47cc403d8f8e00de2e08009032900ce004915280170b140a2800305fd002601182d30076002c19d80090b8223da005c00b05a600ec157835b05a600ec004872301fe012c169803b00161f4400483d902ba17040cb83ab1a5605541c18b748017008c01980090e460b4c01d85c100160eac0c280fd1a8200f41ad80bd007e0c0c1c181ff040233cc01b87d6809702240bb403d8b820b4c01d80090066002c1ad8d411cbe061439181431a5605dc09687d6801717040cb83f90b82065c004872305a600ec1d2835900a600f400483a505a600ec1ac80530b821034025800d0f7a00cc005804d070615bc0658fe71fde410404785a50a6e02cc08780b680a70b1c02f404d881a0f640bb800b01be0b8a005c40d0e460f640ae80751c2e0c0417f869d01ba08b4056801f20822e9c2b786c105c63764005404b8e460f640ae85bd0a921004034800102ee0234119403d874a0f640ae82c51d7e1bbc17f8edd014900ce00487b31d9e1f1c39182d300760f64019835b01fe00f421c911b201a266c07e8d2b21b60c0c1c18ee0807b002476780d10946266a019c0090f663b3c39182d3007603444cd8033087202c4806835b01fe062411780ca806703f4088402782ba02e2005c1db0ca20862004c02300121f0c169803b0cba0d6c157800b0002009c6a0803300f607642568212806735041ad83d902ba238410d821903b6076401f871705f20562005c2d300760024157835b0cba04643e887c30f721704264803300ee01e401383ab00b6003401f87070e421c5c07886ed0ce2012c0e081db0182147c6b681b30a6e002c26385a5009a2bb401e8f4c809b16143f38798807b2bb401e8345196100fe0a1830b228500ce157835b0cba0f640ae8fab11c204f410d81d9000606ec8b883ab010e3b1c6b691430e2e2e2a013c0330011002e3b1845f0c810026169803b0b82002401f800b07f2009c0cb403f8f7a0c940cb81791a821042005c00b030a009e186871d0fad002e1a782c502ba0f640cb83a51c2e068c37782ff1dba4204001809502950026169803b0b82002c1fc819700b600341d583d902ba0d6c00487910b7e1ecc026818300da054401f855309a207ac76385a50b3e09ac29b8f911e5a3acc75b8f971e32172c0a388af1e7a05ac0d9837f1e4607642378475004e01fc7bc884f09b2016201fc35b0cc200dc42089b508061264492816c806f0f640ae827f05062dd410b81bd03410026169803b001617041fc819700b61f5c1ad871d028635040bb8ec722860a6c01f80090b3e17043eb917d0e3a0d6c00683ab0cc201dc3c3849908561d7401b82c9098d00de0728aeb022a00da01fc00b07f20b4c01d85c1032e35043eb871d06b6050c0bb8ec7228607642cf917d0d261e3c02d800d07560f643bf85531a0e01dc029838305920ba414c803f02e201c424a813e80a7)) (q (ReplayFast.packedGroup 6 0x3e56b802f00621eec1a7800f168a0434089800d0e9e38540278ac280632bac0178013005e1f145a1802d07622bf2007c02d15fa0d3c007402d8fa600ba007c017168a3b4c7dd886b103a3efc177802f07be1f140168b43001a003c7258a7907561b3459781930b1203cc804402d87be0b1401787c51686003c1cb8e4b14f21b340228b2f2012162404f40178f7600ba007c02f001e004e3dd8b44801f16441d1802f12b20f243e98afd002e2cbc7f88ad7001e0f9c084886b10da00c47dd8fb710262bac7698ecb204a113c70781170236024c009807f0cc600b413b8224801f005c5978ff115ae2bf42c8800f15564024009819315d5003e14d83a9001e0e1c05a886b053e2b0a007c29b079216dc19f80c9121e207406a87ab1da62b0c189800f15d5005e57e83c90b22005c1228ad6802f00bc57e8017001a04745758031069e392c14d8c73103a3eec064818d155500ee1a682c507aa05741d480671ac6358438b80eb02662c0a018c34f058a21ac018886c80730004010833d003100de06b801a80030004574403580022b02017c001167900ae0008afa804f000458b402580022cb2011c001151d00860008ad4803b0004554401b80022c8a00cc0011681005e1e485b7050a243c40e864d02ea1cb401a40158f261e54010400b80022bec554829d158100160008ad5000a2cfa003c001167d001637c8b2c8003001400a87d115ae00040038027002e008c00c8ff10b52002c2a08065020d002e7f885870712204c45885c900162cba00cc53d0a822cc42008b0c8003001c013802300021504037840114dd005e00380270046000401b807301f1001e00b85a90072005c2d4802f004e000400a80190b0a0e7402485c70ce222c47df879b0e0e001c067800d0046165c2a48e470dba010c080801d015a000400d8a6714f20ac401d4007804e001c00b80190b0a16a42e388af1f6e000418d8a6a8033000453d4017805e009c00080550031001e00b8587004a00bc01380170b0e006415f800d000e13742a485972422015c84a805e804b16a40154019806e2d1a00bc015005e006c01f85a9008216142e388af06a600647948017008e053c0064019802a0ab400d4017802a01041ce802f007e16142d485c711623efc0358047006e00642cb879b0e0e22bc44c8fb706a616a400d83d30002075c7bb80170e5a04341968b870a1e1a9c26a8291013208bc2a880250261011e00087d116950106000801b0b82063c02880270002006c2e0818f0232010201fc001006e034a017c02f0b5200e4000802716f200bc2d485c7007e011c00080db14f500fe000803e808f1f445bb402f804e00dc01740398b0e00ae41785c6804f1f1c00ad11b0003000400280370032009c00a854108022b32013c001000a005429e8ad0802b011c01c802b077a16a4000800515b2018c1a2801b002a009c000800502322b22023c7c3002900e601b8001000a2b6a015c02700020014095402783720056000800515ad000601b8019003600e41a3804d00d201b400085a9077a0364435886d10e63edc7df88871f1e1cb400a858500c6363c09b852f0e0e003486a84dd025200ac8e140158072000406c8873110e00dc00c804d008e100405d819f1619000600d8037003201a40368027009a00e41c8815b00a6161402c800d09ba16f4200854900024844119804b08fe21b42448fbf039e00546c740598b0a0e4400d813711721fb408c804a80a700dc0238b46809b011c013803900a616a41a383911d760364439888704fa1a9c1de83df006e006400d804d166219bc40184c90631014e01b8052808f1f0c013c0590072011c01380d910e6221c2d4803700322d0c2c280af0b9101b60608ec6804f01b402c803700320ecc013806880db00e400680470b4a03644358fb71f1e1cb419e8059006e006400d806900662baa034c87d0071016602385a900720364439888704fa2cba029cb3309562d1a025cd97006e2bba01cc0390fa200dc00c804b0a7a2cbc2a084011615012e01c80530b5200dc00c801b009616141ce85c7009222c43388fbf056e1e6c386870b030a16a42c285c7115e3edc555867512b22a44592806b0782409432686ad06e1012e01c87c7168500e601c84ab006e0064025854101ed012e0258039073a161402985a90b8e22c47df879b0e0e0124338801b006e006402c80c70b3e001454e82af00d200342a48e470dba239401d4069867a01ac56e8119150901662e0803700721e5c3eb404b809600e657e87c315fd00ce1e9859f03ae00cc82e80a701f600e2029c0470fa200dc580403386aa088420391a0803701c42c3806d0b52014c00d8389102622c42e3854100d200dc00c803300ea0162038c071006629a2038c053030a01b40348071077a014c00d83470b5200dc00c803300b22b14031854100eb100455b407180662ad2034c7c300d101b601b8033158d01a60198ac280b300cc029801b158a12ac55e40158e0e005201fc8b11172204c3f6838901b22da42558b6a806700fc029801b00d200cc3e58059006e00642d4916700da01c42e385c90a8202a4402890f10260e24200812e80e322bc4588fb7102620141c48a7080db16a403783891022204c7db88b1100a09f458f405980da00ce0198069006e006401f85a900a6006c03a8071019e01dc02c85c70a82) (q (ReplayFast.packedGroup 5 0xeac0ad83d31c2e068c76e800500020d3c02183ab058a0bfc00186cd004a002401e83d3228600340d8812703c614cc26b810d004606642884001808a00043e8802e8003007c00e8019001e006c003802b072e00fc00083c3000a010c00a8195068a002c00880130e6e009c02d800c803f0064007801b000e00ac1cb803f000200a401186e5000a010c071803510d63edc020401b8f2e00ea002c017005600840028025001e04ec3e18006800b005c0ca8043003e03d40228019007e00143688017005600841a3839100363aec35386b1001e00d411382ab0195007e01d80170056008402183470722011400c83bd0b3600141f2886d1f7e00fc75d8bbb004e16346c7800f0e0e391c006803900c2006c3588034800b005c015802107220d1c0228019077a0f944368fbf003e00c4002401f802e00ac01083470722011400c83bd07ca21b47df801f001a16bc008872d112a008c01c8047003a00b40138fed007500b60198042803f00c40228019002e00ac0108007003e096c012401f800e005c015804500320ef4023801d0042010c1a38391005a04341f2801310d6009c7dd8ed3004604a4091806d081a007a016c0170056011400c83bd00420d1c1c883e510d63edc00d85b31f1e1cb47f1802c808f007401a801b002e00ac010834700ba21ac7db8805003201163dc800e8083010400c4043a2e2003a020c805003500563cb802b00020e5c1a283b7032e06541f0886b10da3edc7df87b900320c6c006801b002a00d4071805b003a3fb4013403f8b66006a01dc00700631f0c007402d832a005e3e8800e802b201448b87ed208a001a009c39301360f92007c02f001e1f145a14011877a35ea007c00f152200bc018801110da004c0748ad6802700444368fbf102621ac7db802d15fa0e5c3c5895905a6004c555801514f2055c2278e0f10ea429411f86010cea2c9400b8b45077a16cc3fc87ab0f5a1bcc310836311c603b43884013802221b40078a91005e0ea40098aeb030e028c53c4013801e2a4401780130063061c53c4013805a2bf4008886d1f7e204c4358fb7005e38a4597859305b2003418d8012802b003c5488187005d00460178013005a2bf41cb83bd07ca07740168afd072e0ef41f2833f1c960a6c0078a91005e209c56b818705e229e400685af002a1cb43d5890f1f6e03240088aaa802b0b141ea9049019a077c804803b1ac20052007c00f007e0034018834b15f900c60178041007e00340188b43001e0f2402180c514f1010e0c5802e80831f045a2403f807e00b457e403f805e16e40188b43001e0eec413813b10d62cbc26e85450daa004a018c7c5005d) (ReplayFast.packedGroup 2 0x21f3c0074001808a005c0158019077a000c002804300021b3401283ab032a0bc400680090e0e1c740038589072e3dcc3cd800b1206225c0794009802e00ac00c83bd000600d4002800100ce00dc00e4003800a00041a782c50086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34864 : (runProg 6 (evenMask 217) (s34864,get4 s34864 0) p34864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h56 h64 h72 h76 h80 h84 h98 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),Z4511,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u98 Z1749 98),Z5509,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2527 49),Z6288,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3665,Z218,Z218⟩,⟨Z1180,(R (R Z4770 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z5674,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6504,Z2763,Z2763⟩⟩,⟨⟨(R Z506 u76 76),Z3875,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1356,(R (R Z4858 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2191,Z5960,Z2191,Z2191⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z768,Z4171,Z768,Z768⟩,⟨(R u93 Z1492 93),Z5216,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6116,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7652,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1051 29),(R Z4559 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z6382,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3724,Z282,Z282⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4804 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u98 Z1968 98),Z5724,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2784,Z6580,Z2784,Z2784⟩⟩,⟨⟨Z550,(R (R Z3983 u8 8) u72 72),Z550,Z550⟩,⟨Z1381,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1381,Z1381⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨(R u124 Z2987 124),Z6975,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4219,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5281 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6152,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3195 128),Z7800,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z4659 u56 56),Z1106,Z1106⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨Z2626,Z6424,Z2626,Z2626⟩⟩,⟨⟨Z340,Z3771,Z340,Z340⟩,⟨(R u29 Z1267 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2051 u56 56),Z5788,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2834 u103 103),Z6612,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4014 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1414,(R (R Z4897 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u12 Z2260 12),Z6034,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3028 124),Z7285,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z927,Z4362,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5429,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6202,Z2435,Z2435⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,(R Z4719 u56 56),Z1143,Z1143⟩,⟨Z1854,Z5615,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6464,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R (R Z4840 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2880 128),Z6654,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4043 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z5129,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6074,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),Z7541,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u84 Z972 84),Z4446,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1627 u16 16),Z5462,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6246,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1032 84),Z4527,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 Z1754 98),Z5522,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6356,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1940,(R Z5694 u56 56),Z1940,Z1940⟩,⟨Z2770,Z6514,Z2770,Z2770⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨Z1360,(R (R Z4862 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2209,Z5968,Z2209,Z2209⟩,⟨Z2952,Z6756,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z813 80),Z4183,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1496 93),Z5225,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z6124,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z7663,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z4587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z5551 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z6390,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1229,(R (R Z4808 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨Z2801,Z6588,Z2801,Z2801⟩⟩,⟨⟨Z556,(R (R Z3994 u8 8) u72 72),Z556,Z556⟩,⟨Z1396,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨Z2239,Z6004,Z2239,Z2239⟩,⟨Z2992,Z7087,Z2992,Z2992⟩⟩,⟨⟨Z883,(R Z4238 u56 56),Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z5288 u56 56) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6162,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z7844,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z4674,Z1112,Z1112⟩,⟨Z1836,Z5592,Z1836,Z1836⟩,⟨(R (R Z2652 u20 20) u60 60),Z6432,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z5796,Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z6620,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5064,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),Z6046,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3032 124),Z7325,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z953,(R Z4406 u56 56),Z953,Z953⟩,⟨(R u29 Z1569 29),(R Z5435 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,(R (R Z4754 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u98 Z1858 98),(R Z5621 u56 56),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2713 113),Z6472,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z3847,Z466,Z466⟩,⟨Z1341,(R (R Z4844 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2152,Z5852,Z2152,Z2152⟩,⟨(R u128 Z2884 128),Z6662,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4138,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5141,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6082,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7547,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4455 u56 56),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5469 u56 56),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1036 84),(R Z4538 u56 56),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5526,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6368,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z255,Z3703,Z255,Z255⟩,⟨Z1196,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1196,Z1196⟩,⟨(R u98 Z1956 98),(R Z5704 u56 56),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2776,Z6524,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z518 12),Z3883,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1369,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1369,Z1369⟩,⟨Z2217,Z5980,Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z6798,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4203,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5233,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6136,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7705,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),Z4597,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5557,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z6402,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1236,(R (R Z4813 u8 8) u72 72),Z1236,Z1236⟩,⟨Z1998,Z5752,Z1998,Z1998⟩,⟨Z2807,Z6596,Z2807,Z2807⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3999 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1406,(R (R Z4887 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨Z3012,Z7180,Z3012,Z3012⟩⟩,⟨⟨(R Z907 u20 20),Z4250,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5308 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6180,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,Z4690,Z1124,Z1124⟩,⟨(R u98 Z1846 98),Z5597,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6442,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R (R Z4831 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R Z2081 u72 72) u103 103),Z5806,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2869,Z6632,Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4026 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u84 Z1444 84),Z5089,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 Z2282 124),Z6054,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3037,Z7390,Z3037,Z3037⟩⟩,⟨⟨(R Z959 u20 20),Z4426,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),Z5441,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6218,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨⟨Z139,Z3617,Z139,Z139⟩,⟨Z1158,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨Z1862,(R Z5648 u56 56),Z1862,Z1862⟩,⟨Z2734,Z6480,Z2734,Z2734⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1347,(R (R Z4849 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u98 Z2171 98),Z5910,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u49 Z2895 49),Z6674,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z722,Z4146,Z722,Z722⟩,⟨(R u93 Z1484 93),Z5163,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6090,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3088 124),Z7571,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4467,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5477 u56 56),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2515 113),Z6268,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1040 84),Z4550,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6374,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3716,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1200,(R (R Z4800 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u98 Z1962 98),(R Z5717 u103 103),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2780,Z6573,Z2780,Z2780⟩⟩,⟨⟨Z528,Z3935,Z528,Z528⟩,⟨Z1376,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1376,Z1376⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨Z2978,Z6856,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6144,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),Z7789,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3506,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1098,(R (R Z4635 u56 56) u103 103),Z1098,Z1098⟩,⟨Z1818,(R Z5565 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z316,Z3764,Z316,Z316⟩,⟨(R u84 Z1245 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2031,Z5777,Z2031,Z2031⟩,⟨Z2820,Z6604,Z2820,Z2820⟩⟩,⟨⟨Z564,(R (R Z4007 u8 8) u72 72),Z564,Z564⟩,⟨Z1410,(R (R Z4892 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u12 Z2251 12),Z6020,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3020 u60 60),Z7240,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4330,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),Z5421,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6188,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z4707,Z1135,Z1135⟩,⟨Z1850,Z5610,Z1850,Z1850⟩,⟨(R u84 Z2670 84),Z6452,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨Z1321,(R (R Z4836 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u45 Z2096 45),(R (R Z5819 u56 56) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u128 Z2875 128),Z6640,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1452 124),Z5106,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6066,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,Z7514,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z968 84),Z4433,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),(R Z5450 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6238,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3642,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1165,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1165,Z1165⟩,⟨(R u45 Z1885 45),(R Z5664 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2752,Z6488,Z2752,Z2752⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1351,(R (R Z4853 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u98 Z2180 98),Z5946,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2921 113),Z6681,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4158 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1488 93),Z5176,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6104,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3092 124),Z7605,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z4494,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5484 u56 56) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2522,Z6276,Z2522,Z2522⟩,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),Z4514,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 Z1750 98),Z5512,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z4771 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u109 Z1917 109),Z5678,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6506,Z2764,Z2764⟩⟩,⟨⟨(R Z507 u76 76),Z3876,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1357,(R (R Z4859 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2197,Z5962,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6694,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z776,(R Z4174 u56 56),Z776,Z776⟩,⟨(R u93 Z1493 93),(R Z5218 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7660,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3467,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1057 29),(R Z4574 u56 56),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z5545,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6384,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3729,Z283,Z283⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u98 Z1969 98),(R (R Z5728 u56 56) u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2785,Z6582,Z2785,Z2785⟩⟩,⟨⟨Z551,(R (R Z3990 u8 8) u72 72),Z551,Z551⟩,⟨Z1383,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨Z2236,Z6000,Z2236,Z2236⟩,⟨(R u124 Z2988 124),Z7009,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4227,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5283,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2381,Z6154,Z2381,Z2381⟩,⟨Z3209,Z7810,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3545,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1107,Z4666,Z1107,Z1107⟩,⟨Z1827,Z5587,Z1827,Z1827⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨Z1278,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1278,Z1278⟩,⟨(R Z2052 u8 8),(R (R Z5792 u56 56) u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2835,Z6614,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4015 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2263 u60 60),Z6036,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3029 124),Z7312,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z929,Z4374,Z929,Z929⟩,⟨(R u29 Z1566 29),Z5430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u64 64),Z6204,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,Z4730,Z1144,Z1144⟩,⟨(R u98 Z1855 98),Z5616,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2682 49),Z6466,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨Z1330,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z5837 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2881 128),Z6656,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z671,(R (R Z4046 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1471 29),Z5132,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6076,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3081 124),Z7542,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z979,Z4450,Z979,Z979⟩,⟨(R Z1628 u64 64),Z5463,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),Z6248,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1033 84),Z4530,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1755 98),Z5523,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2553 113),Z6358,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z4777 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1945 u34 34),Z5696,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2772,Z6516,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u76 76),Z3880,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1364,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1364,Z1364⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z2953,Z6766,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z819 80),Z4186,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1497 93),(R Z5227 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6126,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7668,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4590 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1801,Z5552,Z1801,Z1801⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z3741,Z293,Z293⟩,⟨Z1231,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1231,Z1231⟩,⟨Z1987,Z5737,Z1987,Z1987⟩,⟨Z2802,Z6590,Z2802,Z2802⟩⟩,⟨⟨Z557,(R (R Z3995 u8 8) u72 72),Z557,Z557⟩,⟨Z1400,(R (R Z4883 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨Z2997,Z7110,Z2997,Z2997⟩⟩,⟨⟨(R Z904 u20 20),(R Z4239 u56 56),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1532 93),(R Z5294 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6164,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z7846,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R Z4679 u56 56),Z1114,Z1114⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6434,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,(R Z5798 u56 56),Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z6622,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4022 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1440,(R Z5069 u56 56),Z1440,Z1440⟩,⟨(R u124 Z2274 124),Z6048,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3033 124),Z7345,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z954,Z4414,Z954,Z954⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6212,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z4756 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u98 Z1859 98),Z5623,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2719 113),Z6474,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3849,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1342,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1342,Z1342⟩,⟨(R Z2157 u34 34),(R Z5858 u56 56),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u128 Z2886 128),Z6664,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4139,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1475 29),Z5146,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6084,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7559,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u84 Z1017 84),Z4462,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5472,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6262,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1037 84),(R Z4539 u56 56),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5527,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2557 113),Z6370,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z3704,Z256,Z256⟩,⟨Z1197,(R (R Z4782 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u98 Z1957 98),Z5711,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2777,Z6528,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),Z3884,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1370,(R (R Z4869 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u124 Z2973 124),Z6809,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4206,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7716,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,(R Z4606 u56 56),Z1091,Z1091⟩,⟨(R (R Z1814 u97 97) u103 103),Z5558,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z6404,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨(R u84 Z1238 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2001,Z5755,Z2001,Z2001⟩,⟨(R Z2809 u56 56),Z6601,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4002 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,(R (R Z4888 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u12 Z2246 12),Z6014,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3016,Z7181,Z3016,Z3016⟩⟩,⟨⟨Z908,Z4251,Z908,Z908⟩,⟨(R u93 Z1536 93),(R Z5309 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2396 45),Z6182,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨(R u98 Z1847 98),Z5598,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u84 Z2664 84),Z6444,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R (R Z4832 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2082 u72 72),(R Z5812 u56 56),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2870,Z6634,Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4027 u8 8) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u124 Z1446 124),Z5091,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2290 u76 76),Z6056,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3038,Z7493,Z3038,Z3038⟩⟩,⟨⟨(R Z960 u20 20),Z4427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5442,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6220,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z1160,(R (R Z4761 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1869,(R Z5649 u56 56),Z1869,Z1869⟩,⟨Z2742,Z6482,Z2742,Z2742⟩⟩,⟨⟨Z491,Z3855,Z491,Z491⟩,⟨Z1348,(R (R Z4850 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u98 Z2176 98),Z5935,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u49 Z2902 49),Z6676,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,⟨(R u93 Z1485 93),Z5164,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7581,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u84 Z1021 84),Z4470,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),Z5479,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1041 84),Z4551,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1770,Z5533,Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6376,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1201,(R (R Z4801 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u98 Z1963 98),Z5718,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2781,Z6574,Z2781,Z2781⟩⟩,⟨⟨Z529,(R (R Z3978 u8 8) u72 72),Z529,Z529⟩,⟨Z1377,(R (R Z4874 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2230,Z5993,Z2230,Z2230⟩,⟨(R u124 Z2984 124),Z6876,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4214,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5259,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6146,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3181 u64 64),Z7797,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R Z4642 u103 103),Z1099,Z1099⟩,⟨Z1823,(R Z5568 u56 56),Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6418,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,Z3765,Z320,Z320⟩,⟨(R Z1251 u72 72),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2032,Z5778,Z2032,Z2032⟩,⟨Z2822,Z6606,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4009 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1411,(R (R Z4893 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2253,Z6022,Z2253,Z2253⟩,⟨(R Z3021 u60 60),Z7245,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4333,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),Z5422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R Z4714 u56 56),Z1139,Z1139⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R u124 Z2671 124),Z6458,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R (R Z4837 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2107,(R Z5821 u103 103),Z2107,Z2107⟩,⟨Z2876,Z6644,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5111 u56 56),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2301 45),Z6068,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3045,Z7531,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z969 84),Z4435,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1594 93),Z5455,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z6240,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3645,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,(R (R Z4766 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u45 Z1886 45),Z5667,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,Z6498,Z2754,Z2754⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1353,(R (R Z4854 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u98 Z2182 98),Z5954,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2927 113),Z6682,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4159 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1489 93),(R Z5188 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6106,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3093 124),Z7614,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4506,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6278,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3405,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1030 84),Z4515,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1751 98),Z5519,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,(R (R Z4773 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z1920 u97 97) u103 103),Z5679,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2768,Z6508,Z2768,Z2768⟩⟩,⟨⟨(R Z508 u76 76),Z3877,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1358,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨Z2198,Z5964,Z2198,Z2198⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z806 80),(R Z4175 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3098 124),Z7661,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z1065,(R Z4575 u56 56),Z1065,Z1065⟩,⟨Z1791,(R Z5547 u56 56),Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z6386,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4806 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1974,(R Z5730 u103 103),Z1974,Z1974⟩,⟨Z2786,Z6584,Z2786,Z2786⟩⟩,⟨⟨Z554,(R (R Z3991 u8 8) u72 72),Z554,Z554⟩,⟨Z1386,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103),Z1386,Z1386⟩,⟨Z2237,Z6001,Z2237,Z2237⟩,⟨Z2989,Z7017,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5284,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6156,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7825,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3546,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,Z4667,Z1108,Z1108⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6428,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5794 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2836 u103 103),Z6616,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1419 12),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2269,Z6038,Z2269,Z2269⟩,⟨(R u124 Z3030 124),Z7313,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z934,Z4378,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5433,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),Z6206,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,Z4731,Z1145,Z1145⟩,⟨(R u98 Z1856 98),(R Z5617 u103 103),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2694 49),Z6468,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3843,Z459,Z459⟩,⟨Z1335,(R (R Z4842 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2133 u97 97),(R Z5848 u56 56),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2882,Z6658,Z2882,Z2882⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4047 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1472 29),Z5139,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6078,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),Z7543,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z980,Z4451,Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z5464,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6252,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1034 84),Z4534,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 Z1756 98),(R Z5524 u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6360,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z244,Z3689,Z244,Z244⟩,⟨Z1193,(R (R Z4778 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨Z2773,Z6518,Z2773,Z2773⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1365,(R (R Z4866 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2211,Z5976,Z2211,Z2211⟩,⟨Z2964,Z6770,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4187,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),Z5228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6128,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7669,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z4591 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1811,Z5553,Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1232 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1995,Z5742,Z1995,Z1995⟩,⟨Z2804,Z6592,Z2804,Z2804⟩⟩,⟨⟨Z558,(R (R Z3997 u8 8) u72 72),Z558,Z558⟩,⟨Z1402,(R (R Z4884 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z2999,Z7145,Z2999,Z2999⟩⟩,⟨⟨(R Z905 u20 20),Z4246,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1533 93),Z5296,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6172,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1117,Z4686,Z1117,Z1117⟩,⟨Z1838,(R Z5594 u56 56),Z1838,Z1838⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6436,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3797,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5800,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2867,Z6624,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4023 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u84 Z1441 84),Z5071,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2276 124),Z6050,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3034 124),Z7346,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4418,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6214,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4757 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u98 Z1860 98),Z5624,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2720 113),Z6476,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3850,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1343,(R (R Z4847 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2158 u34 34),(R Z5871 u56 56),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2889,Z6666,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z709 80),Z4142,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1476 29),Z5147,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3086 124),Z7567,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4463,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),(R Z5473 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1038 84),Z4546,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5528 u56 56),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6371,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨Z1198,(R (R Z4783 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1960,(R Z5713 u56 56),Z1960,Z1960⟩,⟨Z2778,Z6570,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z522 12),Z3885,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1374,(R (R Z4870 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2223,Z5984,Z2223,Z2223⟩,⟨(R u124 Z2975 124),Z6821,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4207,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5249,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6140,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7725,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z4607 u56 56),Z1095,Z1095⟩,⟨(R Z1815 u97 97),(R Z5560 u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u84 Z1240 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2003,(R (R Z5764 u56 56) u103 103),Z2003,Z2003⟩,⟨(R Z2810 u56 56),Z6602,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4003 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,(R (R Z4889 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2247,Z6016,Z2247,Z2247⟩,⟨Z3017,Z7185,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z920 84),Z4319,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z6184,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,Z4703,Z1133,Z1133⟩,⟨(R u98 Z1848 98),Z5599,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u124 Z2668 124),Z6449,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z415 1),Z3811,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1309,(R (R Z4833 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2083,(R Z5813 u56 56),Z2083,Z2083⟩,⟨Z2872,Z6636,Z2872,Z2872⟩⟩,⟨⟨Z618,(R (R Z4030 u8 8) u72 72),Z618,Z618⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5093,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2297 45),Z6058,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z7504,Z3041,Z3041⟩⟩,⟨⟨Z962,Z4429,Z962,Z962⟩,⟨(R u93 Z1591 93),Z5443,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3619,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1161,(R (R Z4762 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2743,Z6484,Z2743,Z2743⟩⟩,⟨⟨Z492,Z3857,Z492,Z492⟩,⟨Z1349,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1349,Z1349⟩,⟨(R u98 Z2177 98),Z5938,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u49 Z2907 49),Z6678,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4150,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5168 u56 56) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7582,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u84 Z1022 84),Z4471,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u128 Z1650 128),Z5480,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z4555,Z1042,Z1042⟩,⟨Z1773,Z5537,Z1773,Z1773⟩,⟨(R u49 Z2578 49),Z6378,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z272,Z3719,Z272,Z272⟩,⟨Z1203,(R (R Z4802 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1966,(R Z5721 u56 56),Z1966,Z1966⟩,⟨Z2782,Z6576,Z2782,Z2782⟩⟩,⟨⟨Z531,(R (R Z3979 u8 8) u72 72),Z531,Z531⟩,⟨Z1378,(R (R Z4875 u8 8) u72 72),Z1378,Z1378⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨(R u124 Z2985 124),Z6951,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4215,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5273 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6148,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z7798,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z4643 u103 103),Z1101,Z1101⟩,⟨Z1824,(R Z5582 u56 56),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6420,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3767,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R Z5784 u56 56),Z2035,Z2035⟩,⟨Z2828,Z6608,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4010 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1412,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1412,Z1412⟩,⟨(R u12 Z2255 12),Z6024,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3023 u60 60),Z7265,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4338 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),(R Z5423 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z4715 u56 56),Z1140,Z1140⟩,⟨Z1852,Z5612,Z1852,Z1852⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6460,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R (R Z4838 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z5824 u56 56) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2877 128),Z6646,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5114,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2302 45),Z6070,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z7539,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z970 84),(R Z4437 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1595 93),(R Z5456 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3319⟩⟩,⟨⟨⟨Z194,Z3649,Z194,Z194⟩,⟨Z1172,(R (R Z4767 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1894,(R Z5668 u56 56),Z1894,Z1894⟩,⟨(R Z2755 u56 56),Z6500,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1354,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1354,Z1354⟩,⟨Z2185,Z5956,Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6683,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4162,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1490 93),(R Z5189 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6108,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3094 124),Z7625,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u84 Z1026 84),Z4507,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6280,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),Z4526,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1753 98),Z5521,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2549 113),Z6354,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z4774 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1924,(R (R Z5683 u56 56) u103 103),Z1924,Z1924⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R Z509 u76 76),Z3878,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1359,(R (R Z4861 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2199,Z5966,Z2199,Z2199⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z807 80),Z4182,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1495 93),Z5223,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6122,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),Z7662,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6388,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨(R u84 Z1228 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1983,(R Z5731 u103 103),Z1983,Z1983⟩,⟨Z2787,Z6586,Z2787,Z2787⟩⟩,⟨⟨Z555,(R (R Z3993 u8 8) u72 72),Z555,Z555⟩,⟨Z1394,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨Z2991,Z7029,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4237 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5286 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z6158,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3229,Z7835,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z1111,Z4670,Z1111,Z1111⟩,⟨Z1835,Z5589,Z1835,Z1835⟩,⟨(R (R Z2651 u20 20) u56 56),Z6430,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5795 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2837 u103 103),Z6618,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),(R (R Z4903 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2270,Z6040,Z2270,Z2270⟩,⟨(R u124 Z3031 124),Z7323,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z936,Z4381,Z936,Z936⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6208,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z4753 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u98 Z1857 98),Z5619,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2708 113),Z6470,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3845,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1336,(R (R Z4843 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2136,(R Z5849 u56 56),Z2136,Z2136⟩,⟨(R u128 Z2883 128),Z6660,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4123,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5140 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6080,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7544,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z988,(R Z4454 u56 56),Z988,Z988⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5465 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6258,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),Z4535,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5525,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3691,Z247,Z247⟩,⟨Z1195,(R (R Z4779 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u98 Z1951 98),(R Z5703 u56 56),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2775,Z6520,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z513 12),Z3882,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1368,(R (R Z4867 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨Z2965,Z6771,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4194,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5231 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6134,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7680,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5555 u56 56),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6396,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z4812 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1996,(R Z5749 u56 56),Z1996,Z1996⟩,⟨Z2805,Z6594,Z2805,Z2805⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3998 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1403,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1403,Z1403⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨Z3011,Z7165,Z3011,Z3011⟩⟩,⟨⟨(R Z906 u20 20),Z4247,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5299 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6178,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z4687,Z1119,Z1119⟩,⟨(R u98 Z1845 98),Z5596,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u124 Z2662 124),Z6440,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5805,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u128 Z2868 128),Z6630,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4025 u8 8) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 Z1443 124),Z5072,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2280 124),Z6052,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3035 124),Z7380,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4422,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5439 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2479 80),Z6216,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R Z4758 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1861,(R Z5639 u56 56),Z1861,Z1861⟩,⟨Z2731,Z6478,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z475 12),Z3852,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1345,(R (R Z4848 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2159,Z5874,Z2159,Z2159⟩,⟨Z2893,Z6668,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z712 80),Z4143,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),Z5159,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),Z7570,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4466,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5475,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2514 113),Z6266,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),Z4547,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5530,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2575,Z6372,Z2575,Z2575⟩⟩,⟨⟨(R Z268 u8 8),Z3710,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1199,(R (R Z4799 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u98 Z1961 98),Z5716,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2779,Z6572,Z2779,Z2779⟩⟩,⟨⟨Z524,Z3886,Z524,Z524⟩,⟨Z1375,(R (R Z4871 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨(R u124 Z2976 124),Z6831,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4210,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5254 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6142,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z7769,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5564 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z3763,Z314,Z314⟩,⟨Z1242,(R (R Z4816 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨Z2817,Z6603,Z2817,Z2817⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4006 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1409,Z1409⟩,⟨(R u12 Z2249 12),Z6018,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3018,Z7207,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z921 84),Z4325,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6186,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,Z4706,Z1134,Z1134⟩,⟨Z1849,(R Z5604 u56 56),Z1849,Z1849⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6450,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3813,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5816,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2874 128),Z6638,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4031 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1450 84),Z5105,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z7505,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z967 84),Z4431,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),Z5445,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z6228,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3620,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1164,(R (R Z4763 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u45 Z1873 45),Z5654,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2751,Z6486,Z2751,Z2751⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1350,(R (R Z4852 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2178,Z5942,Z2178,Z2178⟩,⟨(R u49 Z2908 49),Z6680,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4154,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5174 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7597,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u84 Z1023 84),Z4487,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5482 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6274,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4558 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1786,(R Z5538 u56 56),Z1786,Z1786⟩,⟨(R u49 Z2579 49),Z6380,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3722,Z281,Z281⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4803 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u98 Z1967 98),Z5723,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2783,Z6578,Z2783,Z2783⟩⟩,⟨⟨Z538,(R (R Z3982 u8 8) u72 72),Z538,Z538⟩,⟨Z1380,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1380,Z1380⟩,⟨Z2233,Z5996,Z2233,Z2233⟩,⟨(R u124 Z2986 124),Z6952,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),Z5279,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6150,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,Z7799,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3531,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1105,Z4654,Z1105,Z1105⟩,⟨Z1825,(R Z5583 u56 56),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6422,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3769,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1266 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2041,(R Z5785 u56 56),Z2041,Z2041⟩,⟨Z2831,Z6610,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4011 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1413,(R (R Z4896 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u12 Z2257 12),Z6030,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3026 124),Z7275,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z926,(R Z4354 u56 56),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5425,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z6200,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R Z4718 u56 56),Z1142,Z1142⟩,⟨Z1853,(R Z5613 u56 56),Z1853,Z1853⟩,⟨(R u84 Z2673 84),Z6462,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z4839 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,Z6648,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4042 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5118,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6072,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7540,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u84 Z971 84),Z4443,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u49 Z2502 49),Z6244,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,(R (R Z4769 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u109 Z1905 109),Z5671,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),Z6502,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1355,(R (R Z4857 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6684,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4167,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7641,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4510,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5504 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34864 ok34864)
