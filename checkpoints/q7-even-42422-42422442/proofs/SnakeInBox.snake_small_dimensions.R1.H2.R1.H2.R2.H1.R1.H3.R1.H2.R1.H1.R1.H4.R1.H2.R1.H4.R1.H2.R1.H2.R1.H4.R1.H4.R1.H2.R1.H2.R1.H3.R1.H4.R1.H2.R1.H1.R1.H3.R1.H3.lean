import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s28146 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342711) (lf 91270471270436) (lf 548871)) (node (lf 128105521160329) (lf 1144037463741677664) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 819750794927980590) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 11007123492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11342520455) (lf 107212987547678) (lf 130857722298476) (lf 11342520455)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 9298113875234985246772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880279) (lf 1071965573368102982) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 1008901980485607470) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 864777994706092062) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 112155421147208) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8560226073697495678984) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1008911880586788928) (lf 14966579351) (lf 14966579351)) (node (lf 12953575609) (lf 123156577386568) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 6789149498030877360148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 734173611149213724) (lf 8560172045895129923620) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 9371657643955939688476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 1144009971320029230) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 1107976778201088038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537246853) (lf 94569275613228) (lf 9002947957855609290808) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 7896161312436369653788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 100060793208886) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896633) (lf 1108013062084804712) (lf 16577896633) (lf 16577896633))) (node (node (lf 3691241495) (lf 107214463942708) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 1008918473160114252) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 6051207673089068548108) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 138551552344136) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 783720897994670124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 9002839851673342902292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 8707800042780114944038) (lf 11074117765)) (node (lf 1433647) (lf 9371720694350722990108) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 7527091336166825705524) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 15973179502) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961593105864873598982) (lf 123156577935456) (lf 1098997069488488516) (lf 9961593105864873598982)) (node (lf 135801968418967) (lf 1134999475678314526) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 9371909859828724056118) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 7674521149379438624776) (lf 2072827) (lf 2072827))) (node (node (lf 3825393673) (lf 100066497462326) (lf 3825393673) (lf 3825393673)) (node (lf 12953559197) (lf 9372080983420424912926) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1144037459110920270) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 8707908114877520871436) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 116553870327875) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 864785691287486508) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577847527) (lf 1130511268542185492) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 9003074038853966594068) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 92369916772382) (lf 14497136710) (lf 4765048839)) (node (lf 3691421747) (lf 9371756723147742019612) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 98961281581108) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 1130517868833275972) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358739894408) (lf 1008900880973979692) (lf 9003083079038570184784) (lf 114358739894408)) (node (lf 106115288719529) (lf 7084360459103108497438) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 9371864829330008408128) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 7674674271766769500168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164980977407000588) (lf 1144014369366499382) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 864791195288076342) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1130494775062216712) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 972886380693209102) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 1135023667417153620) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 8265105209906579554348) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1130504671606538262) (lf 16040943819) (lf 16040943819)) (node (lf 3195235) (lf 7674674279463350894614) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 107763145932836) (lf 1204357)) (node (lf 8560118005452542083208) (lf 756691609286066204) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323589) (lf 9371765740242601426990) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 16845684774) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597722763) (lf 963859941058854942) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 963856087936204828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 9371909858729212428340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 138003206504528) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1144026463994478664) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1044953869933412360) (lf 3326211) (lf 3326211))) (node (node (lf 12953313437) (lf 1135012667535679552) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 1135019267558703180) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 114359142055956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 774708756574732316) (lf 1062968270321975332) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 954855490448949276) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232104501263) (lf 963865983540903982) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976937) (lf 16845930564) (lf 7449976937) (lf 7449976937))) (node (node (lf 13758603405) (lf 107214464679988) (lf 7674737355146901635140) (lf 13758603405)) (node (lf 65424767508503) (lf 8265105201110486532124) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1144014369366540342) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580633) (lf 1130538762373087342) (lf 16443580633) (lf 16443580633))) (node (node (lf 47832447049751) (lf 1008905283517022260) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 963857187447881758) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 9371900864724097204300) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 9076536751577721241612) (lf 3211535) (lf 3211535))) (node (node (lf 1466531) (lf 954875282128011340) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 810742495758942252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274567) (lf 1130511268139532302) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 972885281584218132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 954870333855924252) (lf 14497022008) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 8264925057125391384604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 8264961099116549947444) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 16510050422) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 139649252352126) (lf 8560226107782356140102) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 918839882200711232) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 972867688592605192) (lf 2072701) (lf 2072701))) (node (node (lf 153935386165268) (lf 100066497511478) (lf 153935386165268) (lf 153935386165268)) (node (lf 16980091061) (lf 1135001675372658732) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 9298167936022699835476) (lf 15101305049) (lf 15101305049)) (node (lf 3490079) (lf 972859992413749262) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 123151745400899) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 8265006130714777223212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1130517865612050452) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 91269531746326) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 14497218640) (lf 13355786375)) (node (lf 12148170899) (lf 819740899323330588) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 1144013269854912564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547829) (lf 1130533261996294212) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 8781713156148537688168) (lf 14161191059)) (node (lf 12953526453) (lf 7896017198347805163550) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1135012667535769664) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 7305793433487435923464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312397) (lf 107215269199936) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 1008906383364194358) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 82473304375316) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 1008923970718318659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 9371954890327439704108) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 936833944711200790) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 8707745990788493377558) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 127554355527716) (lf 1204359)) (node (lf 3154485291) (lf 6715326497336932417564) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 7822284274044454305838) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 891803996086911014) (lf 8523735087) (lf 8523735087))) (node (node (lf 24740957888523) (lf 1008893184392585246) (lf 8707746009480191049784) (lf 24740957888523)) (node (lf 134702591025317) (lf 918820091125661724) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 864791188845625398) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1071971068778758224) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087519248530) (lf 864790088998453300) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 918821190503039006) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1008922871206674504) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 1108004264716713992) (lf 3514795) (lf 3514795))) (node (node (lf 15101075615) (lf 1144021520621748288) (lf 15101075615) (lf 15101075615)) (node (lf 1614019) (lf 1008922876038611028) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 882790748511567884) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 130851816718356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 810733699330375708) (lf 14496874534) (lf 4630618117)) (node (lf 130303739125925) (lf 6420241642551826022428) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 8265105211006091182126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944145) (lf 16846028880) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552835717) (lf 105564391891008) (lf 9076689904751377694788) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 9371954881531346681884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 9371864823832450269238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 7305577260705321746440) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 819742003734659206) (lf 1135006070465912884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 8265096195010743402526) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 9298167931624653324364) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 14496661516) (lf 3424537) (lf 3424537))) (node (node (lf 10773348927598900822020) (lf 1008918473160097859) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 675621316220600340) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 8560181044298291658772) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543577607) (lf 1008892084880957468) (lf 135252279214136) (lf 1543577607)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 7527136372163099492404) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781667380) (lf 1130517868027969592) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14026924173) (lf 864785697394393132) (lf 1071975471858434118) (lf 14026924173)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1008911876090298432) (lf 680011) (lf 680011)) (node (lf 1139548161054703836) (lf 114358336749576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 253979) (lf 963877534855512118) (lf 253979) (lf 253979)) (node (lf 9298023808193998979228) (lf 1008901985317683246) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843877) (lf 9372081014206750490710) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 7231862345302922264590) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109418018) (lf 139651063988302) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 963864884029227052) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257833) (lf 1130538756333289492) (lf 15638257833) (lf 15638257833)) (node (lf 3440987) (lf 114359276273686) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 878301993499017246) (lf 15571026024) (lf 11208417415)) (node (lf 16308920467) (lf 9297978754052024352796) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9298077846437966217268) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 1107993270875504708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 9298113881832055013440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040481) (lf 8707745983091911983112) (lf 1040481) (lf 1040481))) (node (node (lf 1302559) (lf 107215269249088) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 954868685393788992) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1130531058946473992) (lf 1925315) (lf 1925315)) (node (lf 3522863) (lf 7674521155976508391444) (lf 3522863) (lf 3522863))) (node (node (lf 92919941079177) (lf 1135024766928781398) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 810743595673223214) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 138003206029334) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3285391) (lf 8560181045397803286550) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 135250937036836) (lf 1335435)) (node (lf 11611234443) (lf 7822131141761518780444) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 9371810776238875213870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1130533259983028262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 1135014319085289502) (lf 8560181064089500958776) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 9298077833243826683932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 8265006136212335362102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310192311) (lf 1130538760359821392) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 918833285130903604) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1008893184392626206) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1144031961552699464) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 1843393) (lf 117658683621448) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 1144031964371599446) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 118757658820620) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 7674674278363839266836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 864776894858919964) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 1062952877763674276) (lf 7527046286976412385308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 9371954891426951331886) (lf 44535523156041) (lf 44535523156041)) (node (lf 860241) (lf 15570264168) (lf 860241) (lf 860241))) (node (node (lf 43433863667727) (lf 11275624526) (lf 9076734940747651481668) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 864783498035593246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 7896161326730020814902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134155989614776) (lf 8781316786604770230280) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 963870386419851398) (lf 1144021519816441908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 9298122870339612098590) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1144030862041055310) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 8707691942095406694412) (lf 3440925) (lf 3440925))) (node (node (lf 125905692598437) (lf 1135019269370642508) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 819749695013699628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 10403086356) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 1044953870738718740) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 1135014318951071772) (lf 127556503011396) (lf 2617368583)) (node (lf 1071961176664260750) (lf 7822230220953321111580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 16980549875) (lf 1107986673805738040) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155209) (lf 94568939372588) (lf 8707908152260916215888) (lf 1155209)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 7822338327135587500096) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 130851011411976) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 1135007172595253302) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 963869287578779700) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 138005084799003) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 101164599672846) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 1008922871206674499) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 8265060173910305767468) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 10403102742) (lf 7449976939) (lf 7449976939)) (node (lf 3375457) (lf 130851950936086) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 89620801454110) (lf 129757942218856) (lf 1122313)) (node (lf 64324987412517) (lf 864776895597117468) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 1135006070466002996) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975031351) (lf 118760544624710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704491029) (lf 95668451000366) (lf 5704491029) (lf 5704491029)) (node (lf 516147) (lf 7822239229252087496734) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 9371909865326282195008) (lf 8389402717) (lf 8389402717)) (node (lf 1024065) (lf 972886380290555912) (lf 1024065) (lf 1024065))) (node (node (lf 10551960982613777399822) (lf 963875884313002048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 1144019869743693888) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 90169885884436) (lf 3506485) (lf 3506485))) (node (node (lf 128104447402121) (lf 1135030259721961539) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 9297969756748374245422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 1130537656955863062) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342709) (lf 1062968269382451222) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 1144052854756982908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 16845668388) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11342520453) (lf 954852741804097566) (lf 134156257230956) (lf 11342520453)) (node (lf 93089501971846011145191444) (lf 9371810766343270563868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 9371900851529957670964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 1130537660177088582) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283283) (lf 1008913530592428078) (lf 117110136283283) (lf 117110136283283)) (node (lf 417819) (lf 7527136360068471586846) (lf 417819) (lf 417819)) (node (lf 8389369933) (lf 954875276826345544) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 8707800026287440527368) (lf 3219847) (lf 3219847))) (node (node (lf 12819095695) (lf 1008911876090257472) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 138549740404808) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 698140415009931276) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 101165002326036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 711654507528044572) (lf 9076680879959936892964) (lf 1089541)) (node (lf 1417261) (lf 810740302372831260) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 8265060175009817395246) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017663150) (lf 12349300792) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11610988677) (lf 95668787241006) (lf 1062968271664152632) (lf 11610988677)) (node (lf 1499191) (lf 8265096193911231774748) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 963870381587365942) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 1130537662727225452) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838725143) (lf 954862087988478004) (lf 5838725143) (lf 5838725143)) (node (lf 2056347) (lf 8265060166213724373022) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1144026463994495052) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 972859992279531532) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 139651063988296) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 747682759824424974) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 9076626827968315326484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 85767142006812) (lf 1044953871946678310) (lf 13221601413)) (node (lf 25841409253391) (lf 7084333436405832597532) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 819754093462863924) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 16846274670) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 123156577386563) (lf 8707908145663846449220) (lf 10671480971)) (node (lf 135801968320663) (lf 1144006674933071902) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 9298167919530025418806) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089211) (lf 972859992011096072) (lf 2089211) (lf 2089211))) (node (node (lf 3825377289) (lf 107214598111286) (lf 3825377289) (lf 3825377289)) (node (lf 16980123837) (lf 94569274867756) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 1144052852273938510) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 6051198666989325418510) (lf 3408159) (lf 3408159))) (node (node (lf 125905692565637) (lf 116561319460942) (lf 125905692565637) (lf 125905692565637)) (node (lf 117661100425350) (lf 7527136367765052981292) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911047) (lf 891797948303196180) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 90170020102166) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 107213659291678) (lf 127556637229126) (lf 9597689991)) (node (lf 3691405331) (lf 7084369465202851627036) (lf 3691405331) (lf 3691405331)) (node (lf 64327135158341) (lf 954862082686779444) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549845) (lf 118760410406980) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 9076870055333542608976) (lf 1204243)) (node (lf 12953526455) (lf 7527082316872943042590) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 954868679756595264) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 972878683709046792) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478164998020038606868) (lf 1144021519950659638) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 918834390816620598) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 10402988040) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 972891878251429902) (lf 3326247) (lf 3326247))) (node (node (lf 127004935774343) (lf 1144030864524427348) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302214667) (lf 9298122878036193493036) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 1130511268676403222) (lf 16040943787) (lf 16040943787)) (node (lf 3309923) (lf 972878684648570902) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 108862657576996) (lf 1335429)) (node (lf 1044936279962468488) (lf 6346391615862070296604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724033677) (lf 864786790799114286) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 963857187447791646) (lf 7674728341350577111096) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 1008892084880998428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 9298167918430513791028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1044949473161969744) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 819754099167117364) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 138546787237960) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1062968268442927112) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 1135014321366990912) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 123156577386574) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 10403020812) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 14496727060) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 783715955829489692) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1008898685977493532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028197523471) (lf 1008901980485697582) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 13288824902) (lf 909421) (lf 909421))) (node (node (lf 13758734477) (lf 100066832859171) (lf 972886384317087812) (lf 13758734477)) (node (lf 30239992635415) (lf 9298122869240100470812) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580601) (lf 8559919828922833928200) (lf 16443580601) (lf 16443580601))) (node (node (lf 118208171532435) (lf 1008905279020490804) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1008893184392675358) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 8265105227498765598796) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 101164465455116) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 810742496161595436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1130517865209397262) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 8560172037099036901396) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7231862348606289805445) (lf 963859940924637212) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 9297942725255005323292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 9297978767246163886132) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 16846340214) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 8707800060372300988486) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 105558351347776) (lf 1007709) (lf 1007709)) (node (lf 8389566573) (lf 972868788104249352) (lf 8389566573) (lf 8389566573))) (node (node (lf 153935386148872) (lf 100060793167926) (lf 153935386148872) (lf 153935386148872)) (node (lf 12684992669) (lf 819750800967778350) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 9371954912317672259668) (lf 15101305041) (lf 15101305041)) (node (lf 3522847) (lf 6125057700878335901710) (lf 3522847) (lf 3522847))) (node (node (lf 8412526037914533249156) (lf 123158389325902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 9298023798844391161900) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1071941933398343700) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 101165136543766) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134610055) (lf 810734798842003486) (lf 127557308317776) (lf 10134610055)) (node (lf 16308936883) (lf 7822239228152575868956) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 918833285265195060) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443416757) (lf 1071964473856475204) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 1144021519279570988) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 8264952079822667284510) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 1144019866924728384) (lf 1728667) (lf 1728667)) (node (lf 1040509) (lf 7674728314962298044424) (lf 1040509) (lf 1040509))) (node (node (lf 12684861589) (lf 918839882200670272) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 1144014372185554998) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1130517864806744072) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 6789077440436839301140) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 9372080991117006307372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 1130517865746268182) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 8781532967083465801750) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 129753378816036) (lf 1335431)) (node (lf 3020251147) (lf 7084261378811794538524) (lf 3020251147) (lf 3020251147)) (node (lf 130305886822541) (lf 7896071250339426730030) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1130512369261789222) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 9076680890955053170744) (lf 42334217805837)) (node (lf 134702591025301) (lf 7822338307344378200092) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672326) (lf 7527136373262611120182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310421687) (lf 1098992668690514000) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087049461892) (lf 878307492533633076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 86866653675550) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1144030862041055304) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 8707908112678497615880) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 112163272884296) (lf 1581213) (lf 1581213)) (node (lf 1630403) (lf 1135023665605214292) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130511268005314572) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 134150351650836) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 819744752848519196) (lf 127554489745446) (lf 2483200005)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 9298122879135705120814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909393) (lf 1769627) (lf 909393) (lf 909393))) (node (node (lf 112711552966797) (lf 105564391104576) (lf 972891881875308612) (lf 112711552966797)) (node (lf 93696104730989123407855654) (lf 9372080982320913285148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1008906378532208694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306679992) (lf 7674512142180183867400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 963857191810515078) (lf 1135014320561684532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 9298113863140357341214) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9371954907919625748556) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 129751768203276) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 9297969755648862617644) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 1130485979774369812) (lf 7986798663) (lf 7986798663)) (node (lf 3359055) (lf 8560226080294565445652) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 108864805060676) (lf 2617319431)) (node (lf 855780147877691534) (lf 810733699665920028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 864790089736650804) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 1130533261190987832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1171593) (lf 864785690951942188) (lf 1044953874765250640) (lf 1171593)) (node (lf 35737953558581) (lf 6641611579735509680158) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1135012667535720512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703804) (lf 14496628744) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1286299) (lf 1008906383028650038) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 819754099502661684) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 9372081019704308629600) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 7305649321597894688782) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794593103878) (lf 963886879429279828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 1135001672419442732) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 738675561106538518) (lf 15638241449) (lf 15638241449)) (node (lf 3473755) (lf 14496743446) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 15839461484) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 9371765730346996776988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 9371864822732938641460) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 1130538759554515012) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1946329107) (lf 864786796906020910) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 819741998432305182) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525)) (node (lf 1040449) (lf 9002893888271801679880) (lf 1040449) (lf 1040449))) (node (node (lf 10551816850382935736334) (lf 954868685058244672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 963875884648546368) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 1130533257969762312) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 972859992816402452) (lf 3375413) (lf 3375413))) (node (node (lf 128104447402149) (lf 1144031961552699459) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 7822230230848925761582) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1044920335768289302) (lf 139104127639757) (lf 139104127639757)) (node (lf 3482023) (lf 972891878788300822) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 7231952429390097743908) (lf 1597579)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 918829986596061230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 1071947981182058534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472331) (lf 1144003926154002462) (lf 972891881070002232) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 9371864809538799108124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 9298023804341949300790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 130856380489838) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563219) (lf 918841538447507508) (lf 2080563219) (lf 2080563219)) (node (lf 1466523) (lf 1134993975838048286) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 1135030259721961544) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 123158188507292) (lf 123158389325896) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412161093) (lf 1135030262674980960) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 972878684514353172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 878307490923020316) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 9372080992216517935150) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 16846225512) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448981879698046982) (lf 116559508168788) (lf 1044953873959944260) (lf 9961448981879698046982)) (node (lf 93696104730988573316399126) (lf 92369580523550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 9371900852629469298742) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 82472499068936) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551422750854) (lf 864791194952532022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 9371909846634584522782) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1008923970718318670) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 972885281047347212) (lf 3473693) (lf 3473693))) (node (node (lf 99517145063557) (lf 1144026466477916236) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 1062968269248233492) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 129755526299716) (lf 4764852231)) (node (lf 1071961176664227982) (lf 7896017197248293535772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 16443662549) (lf 1130538758749208632) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026907785) (lf 954857689941966892) (lf 9003056057440805912656) (lf 14026907785)) (node (lf 106115288719541) (lf 9297942726354516951070) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 7896125303430559924288) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 134149546344456) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1135007169977540662) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1008905283852566580) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130481580922486792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 114358739402766) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 1008922877850550356) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 9298077842039919706156) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 16845553686) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 135249997512726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899020807) (lf 918823944785068062) (lf 130857453863016) (lf 4899020807)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1144013269854961716) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 138003206422598) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5704687637) (lf 107214061289518) (lf 5704687637) (lf 5704687637)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 9298167925027583557696) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 8560181037701221892104) (lf 8389402689) (lf 8389402689))) (node (node (lf 86441664369572064459407374) (lf 963875879145463872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 112161460944968) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7231862348601457147924) (lf 3522869) (lf 3522869))) (node (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 9371756733043346669614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1107970730551590934) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211639) (lf 1071975468637208598) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 7231871364596804927524) (lf 1106053)) (node (lf 1044936279962468516) (lf 1144052852273938499) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871693) (lf 8264961095818015064110) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 828752501791981604) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 92368171745412) (lf 954849988058832926) (lf 135255768875116) (lf 92368171745412)) (node (lf 93091568025198314593337380) (lf 918820090991411228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 8265105214304626065460) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 1107994370387132486) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626117) (lf 1135002774548742190) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 963882476215304264) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 9002947931467330224136) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 139649252048968) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1130485979237498892) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 107762072190996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 92369916755996) (lf 972886382169604132) (lf 872488965)) (node (lf 24741897609229) (lf 819747501627588636) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 9298077843139431333934) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017630382) (lf 16845832248) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13758472325) (lf 107214062026798) (lf 1071975470918910008) (lf 13758472325)) (node (lf 31339772698647) (lf 9298113862040845713436) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1008906378532159542) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 1130537662861443182) (lf 16577798329) (lf 16577798329))) (node (node (lf 5838921751) (lf 963869287243235380) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 7896161338824648720460) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 112155421147203) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 6715425585324827770924) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 10403037198) (lf 7449944167) (lf 7449944167)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 954852741669879836) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 61026049810471) (lf 783712101901647900) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 7822239241346715402292) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 16375832692) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 123158389915744) (lf 9076843027138708570180) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 6641602572536254922782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 9371954895824997842998) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8559964864919107715080) (lf 2056435) (lf 2056435))) (node (node (lf 1261038683465875464) (lf 918834390481076278) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12685058221) (lf 918828893258481708) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 9298122900026426048596) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 6789068429939049660430) (lf 3440927) (lf 3440927))) (node (node (lf 6641602578041397330052) (lf 117653516173379) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457193447558) (lf 7822284272944942678060) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911015) (lf 1130512368053829652) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 7231862349700968775702) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 774708756708950046) (lf 129755660517446) (lf 10134560903)) (node (lf 7717969971) (lf 819740898920677404) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158293) (lf 1008905279020531764) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549813) (lf 138003206406212) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 1062977069904658536) (lf 10134659219)) (node (lf 12416639145) (lf 810734799580200990) (lf 12416639145) (lf 12416639145)) (node (lf 1826971) (lf 963875879145553984) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 8560117987306438590472) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10478164998020038606860) (lf 105564055601216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 954863187835650102) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 16845438984) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1044953870336065550) (lf 3375405) (lf 3375405))) (node (node (lf 100617059360903) (lf 1144030862041055299) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 9371909854331165917228) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 891797948437413910) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342691) (lf 7674728322658879438870) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 114360215797796) (lf 1597573)) (node (lf 1044936279962452104) (lf 6420178592157042720796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323533) (lf 7527136368864564609070) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 1130504672680280102) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 963877533244899358) (lf 972885284000137272) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1134992876326420508) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1130531063778312272) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 819754092724666420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 139646433083464) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 1071975467697684488) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 1144019869408149568) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 138549740404814) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 16845471756) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 127553281785876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 783712101566103580) (lf 101166210285606) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1134999475544096796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 1135002771931119662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 16845946950) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 100066833752118) (lf 8560181070686570725444) (lf 95118293049477)) (node (lf 65424633258007) (lf 9371909845535072895004) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443449529) (lf 972855593964519432) (lf 16443449529) (lf 16443449529))) (node (node (lf 118208171532423) (lf 1008913530995081268) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 1134993975838097438) (lf 4362575901) (lf 4362575901)) (node (lf 8523604047) (lf 9298122895628379537484) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 108861046964236) (lf 3375385) (lf 3375385))) (node (node (lf 29140078338053) (lf 963882476215304259) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 7822230229749414133804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986864231) (lf 1130534357884059662) (lf 7986864231) (lf 7986864231)) (node (lf 3391821) (lf 9076680871163843870740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 963856087936163868) (lf 130854232637496) (lf 1105927)) (node (lf 11142328850567594852366) (lf 9371729701549977747484) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206733) (lf 9371765743541136310324) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 1130511270958104632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206178758790) (lf 878300894926897196) (lf 1044953874094161990) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 954868679756546112) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 107761266884616) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 954863187500105782) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 864786797241565230) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 9372081013107238862932) (lf 15101272273) (lf 15101272273)) (node (lf 3178789) (lf 90169483231246) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 9371810775139363586092) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130534358286712852) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 107762206408726) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 819744752982736926) (lf 129756331606096) (lf 11208351879)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 7822338320538517733428) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461525) (lf 1130534361507938372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 9297969747952281223198) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 7896161332227578953792) (lf 2056395) (lf 2056395)) (node (lf 8523849825) (lf 972885280778911752) (lf 8523849825) (lf 8523849825))) (node (node (lf 14832345229) (lf 918841539252813888) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 105564391145536) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 118757658787848) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 7231799298206673846292) (lf 3457327) (lf 3457327))) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 7084360467899201519662) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 118757658902550) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 7674737329858134196246) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 130852890460196) (lf 1597575)) (node (lf 3154468875) (lf 711654507863588892) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132676) (lf 8265006131814288850990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1130517866820010022) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797112474035109892) (lf 1134996726899245086) (lf 7674737348549831868472) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 7896125283639350624284) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 864791189248278582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323415) (lf 1130537660848177232) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230220957683957892) (lf 98966985834548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 954849988058873886) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1008923970718318664) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 9003056017858387312648) (lf 3383707) (lf 3383707))) (node (node (lf 1843357) (lf 5235081283) (lf 1843357) (lf 1843357)) (node (lf 1663171) (lf 1008923975550238806) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 936833944040112140) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 7231952420594004721684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 819740898585133084) (lf 129753513033766) (lf 4630814725)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 9371909855430677545006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893033) (lf 2056408) (lf 893033) (lf 893033))) (node (node (lf 7527046286980775231620) (lf 107215269986368) (lf 8560226106682844512324) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 810740302507048990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1135007169977630774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306548920) (lf 972858892499451912) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 963870386419851410) (lf 1144013272338382900) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 9371900839435329765406) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 9372081008709192351820) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 130851279847436) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 1135019267223158860) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 9371756731943835041836) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 747682760227078164) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 8707800032884510294036) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 1134996726765027356) (lf 114362363281476) (lf 4764803079)) (node (lf 1071961176664260774) (lf 7527082315773431414812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 112434676543674628493180980) (lf 1071957876786708536) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14026924169) (lf 918828892922937388) (lf 1062968273274765392) (lf 14026924169)) (node (lf 3825655861) (lf 7084333437505344225310) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1144019866924679232) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 127552476479496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302683) (lf 1008906378532118582) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 864790095776448564) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 85221547401228) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 8560027918612425900046) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 963886874261880899) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 1144008871808401452) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 747682760361295894) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539291) (lf 127553416003606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 15973679214) (lf 13356032135)) (node (lf 1482805) (lf 864776895194464284) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 963869282075787316) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 936857584546742342) (lf 2023543) (lf 2023543))) (node (node (lf 1946329093) (lf 864786790463569966) (lf 1946329093) (lf 1946329093)) (node (lf 499755) (lf 7527091324072197799966) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 8265105220901695832128) (lf 6510321749) (lf 6510321749)) (node (lf 8523620417) (lf 9076680864566774104072) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960965571011592206) (lf 954868679756505152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 1008911880922333248) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1130534357481406472) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 9002686729286012026900) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 1144031966183538774) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 7896017207143898185774) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1071941933532561430) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178869) (lf 8560226081394077073430) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 7305739405685070168100) (lf 1335443)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1008901980485648430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663206) (lf 1130534359494672422) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112710479093899) (lf 1144001175226966046) (lf 8560226100085774745656) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 1008892084881047580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9371810780636921724982) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 138004682965102) (lf 16577896681) (lf 16577896681))) (node (node (lf 3691175955) (lf 98966985883700) (lf 3691175955) (lf 3691175955)) (node (lf 2056371) (lf 1144001175227007006) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1144037459110920264) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 81373255860236) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 138549404860488) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1144037461929738336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1107970729880502284) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 8707691946493453205524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 89620667236380) (lf 972885282792177702) (lf 13221568645)) (node (lf 1062952877763674252) (lf 8264916049926136627228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465229) (lf 7084369478396991160372) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 15838961772) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593097067773902854) (lf 117659019796566) (lf 1062968272469459012) (lf 9961593097067773902854)) (node (lf 101717107859607) (lf 963862689837924382) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 8265105215404137693238) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 7231799291609604079624) (lf 1024123) (lf 1024123))) (node (node (lf 1543675913) (lf 864791188510081078) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 9298167906335885885470) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1135024762163740750) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 1044953870201847820) (lf 3490077) (lf 3490077))) (node (node (lf 125906229469349) (lf 1144026463994478659) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 8264961094718503436332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 828743703551475732) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 1098997066267262996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617434119) (lf 1144000075715338268) (lf 130855037943876) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 8264952078723155656732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 1130512371275055172) (lf 16443662517) (lf 16443662517))) (node (node (lf 1712269) (lf 963864884029186092) (lf 9076843033735778336848) (lf 1712269)) (node (lf 101717107974313) (lf 9371729702649489375262) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 8265060184905422045248) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 7231952413996934955016) (lf 8523800687) (lf 8523800687))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 1135006073419169844) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 698140414741495816) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 14496677902) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 1135023665269669972) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 1008900880974069804) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 828747553654112278) (lf 15906726091) (lf 15906726091)) (node (lf 3440993) (lf 7231952421693516349462) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899020805) (lf 918821190502998046) (lf 134155988795496) (lf 4899020805)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 7896161325630509187124) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 1044943975603830854) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46732801187861) (lf 954858789453594670) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 9297978755151535980574) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 9371954901322555981888) (lf 6241820749) (lf 6241820749)) (node (lf 794689) (lf 8707754990291166740488) (lf 794689) (lf 794689))) (node (node (lf 10671546511) (lf 963877535526600768) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 11274928200) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160357) (lf 1144037461594194016) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 7084369475098456277038) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1130538756467507222) (lf 139104127393965) (lf 139104127393965)) (node (lf 3252619) (lf 8707908120375079010326) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 101166076067876) (lf 1138821)) (node (lf 1044928033423917192) (lf 1144052856904466556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301381) (lf 9297978763947629002798) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298226494919463764140) (lf 11141341222) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 954870333990141982) (lf 134156391448686) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 954848888547246108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 9298122882434240004148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783959) (lf 1130538759688732742) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 1135002771931029550) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1135019264605519944) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9076734907762302648328) (lf 3293443) (lf 3293443))) (node (node (lf 1302685) (lf 1135012670153392192) (lf 1302685) (lf 1302685)) (node (lf 1597507) (lf 1008918477992099916) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 108861583835156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 107213659275292) (lf 8560181053094384680996) (lf 1409359877)) (node (lf 59926403915789) (lf 864783497901375516) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 9371864819434403758126) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696983726) (lf 13154607172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11611119757) (lf 98967322124340) (lf 8707908139066776682552) (lf 11611119757)) (node (lf 65424767508519) (lf 9371900838335818137628) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1135007169977581622) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 1108016360619688046) (lf 16577667257) (lf 16577667257))) (node (node (lf 47830836371475) (lf 963869282075697204) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 8265096220299510841420) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 90169349013516) (lf 3162383) (lf 3162383))) (node (node (lf 1400995) (lf 112163272900684) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 7084360466799689891884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986815079) (lf 16845488142) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 7674728321559367811092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 954848888547205148) (lf 114361557975096) (lf 13221666949)) (node (lf 61026049777679) (lf 7822203199355556839452) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 7896026217641687826484) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 16846323828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 138549740724348) (lf 972891882009526342) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 774706002158518302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 9372080996614564446262) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 90169080578056) (lf 2056427) (lf 2056427))) (node (node (lf 153933104447496) (lf 918834384642531382) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058205) (lf 1008900885806055468) (lf 12685058205) (lf 12685058205)) (node (lf 15101321425) (lf 9371909876321398472788) (lf 15101321425) (lf 15101321425)) (node (lf 3473695) (lf 6051207674188580175886) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113757855906) (lf 117660831105102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 7896071249239915102252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 936833944576983060) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 7305649325995941199894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 783715955963707422) (lf 130855172161606) (lf 11208302727)) (node (lf 12282405043) (lf 7527091322972686172188) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1135006070465953844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1130531062973005892) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 1071984269159415912) (lf 12013707411)) (node (lf 106115288703145) (lf 7822230222052832739358) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 1008911876090347584) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 8707691939896383438856) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 85837127663780156267462668) (lf 105557948653632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 963870387090407478) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1071975468100337678) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 1144030866671910996) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1130512368188047382) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 8560172038198548529174) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 14496858148) (lf 1138823)) (node (lf 1400875) (lf 6641539521041959993372) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 864786791201767470) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 1130511269750145062) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 8560172056890246201400) (lf 1155085)) (node (lf 101716973625493) (lf 1144000075715379228) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 9372080995515052818484) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1071971070926241872) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 864790095440904244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056381) (lf 9371810767442782191646) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 963886874261880904) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1098997065461956616) (lf 3482023) (lf 3482023))) (node (node (lf 1843359) (lf 1144019866924638272) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 963886879764824148) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 828747552983023628) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 129752305074196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 810737553593761820) (lf 114360350015526) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 1144006674798854172) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909417) (lf 13959913552) (lf 909417) (lf 909417))) (node (node (lf 112710479093893) (lf 107214598897718) (lf 8707755023276515573828) (lf 112710479093893)) (node (lf 65424633159703) (lf 9298167905236374257692) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 9298077847537477845046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 15638143161) (lf 7231790284410349322248) (lf 15638143161) (lf 15638143161))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 1144001175227056158) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 9371909871923351961676) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 114358605185036) (lf 3408153) (lf 3408153))) (node (node (lf 10773348923200854310916) (lf 1008918477656555596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 7896017206044386557996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 698140415546802196) (lf 7449927751) (lf 7449927751)) (node (lf 3440973) (lf 7674737328758622568468) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006706695) (lf 1008895937198424092) (lf 134152767569976) (lf 1006706695)) (node (lf 131403384971431) (lf 6715425576528734748700) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034097868) (lf 864790089333997620) (lf 15034097868) (lf 15034097868)) (node (lf 13724936101522781798452) (lf 1130512370469748792) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171597) (lf 819749701120606252) (lf 1062968272603676742) (lf 1171597)) (node (lf 9076653868811560468630) (lf 9297933719155262193694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 963875879145504832) (lf 1007711) (lf 1007711)) (node (lf 139104664527037) (lf 108860778528776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 237595) (lf 963870386754863158) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 95668786495534) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976714764496) (lf 9298167937122211463254) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 6789140487533087719438) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 918828887084433452) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1130537656821645332) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391835) (lf 108861718052886) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 819741998096760862) (lf 130855843250256) (lf 13355835527)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 8265060178308352278580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1130537660042870852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 810743594935025710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992488) (lf 9371756724247253647390) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 8523849793) (lf 8560172030501967134728) (lf 8523849793) (lf 8523849793))) (node (node (lf 8117414155484147122316) (lf 105558351306816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 918839888374759488) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 138003205914632) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 7305586274501646270484) (lf 3506479) (lf 3506479))) (node (node (lf 101716168335525) (lf 1135024762163740739) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 810743595270570030) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 118757323137046) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244397) (lf 972886381230080022) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 134151425392676) (lf 1204363)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 9298023799943902789678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 1044926383417786406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887797121270128132100) (lf 1134993975838007326) (lf 972886383511781432) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 8265060165114212745244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 7896071254737473241142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323383) (lf 1107999867945271376) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 954862087519248516) (lf 918833290969448500) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056383) (lf 963857187447832606) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1135024762163740744) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 9076842994153359736840) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 13086867528) (lf 15101075613) (lf 15101075613)) (node (lf 1728707) (lf 1135024765116842070) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130517865075179532) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 864780749122306076) (lf 135251071254566) (lf 9463472261)) (node (lf 846771849111306380) (lf 7084324429206577840156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 9298167915131978907694) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 15570526312) (lf 893009) (lf 893009))) (node (node (lf 1171471) (lf 11275624520) (lf 8707800059272789360708) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 819747501761806366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1144014369366589494) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135255501242552) (lf 8559955857719852957704) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 963870385950048390) (lf 1144013269854871604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 8265105202209998159902) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1008922871206674510) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 134149814779916) (lf 3391773) (lf 3391773))) (node (node (lf 95119098552453) (lf 1135019264605519939) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 7084369473998944649260) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 1130494775867523092) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 9002947938064399990804) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543626759) (lf 1134992876326379548) (lf 14497120324) (lf 1543626759)) (node (lf 1071952929991475342) (lf 810733700068573212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 7896071253637961613364) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101521842143284) (lf 1098979474550980664) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1712271) (lf 918841537910636588) (lf 1098997070293794896) (lf 1712271)) (node (lf 4362543159) (lf 783713201815928862) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 918839882334961728) (lf 1810643) (lf 1810643)) (node (lf 1139548160517701820) (lf 129751499767816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269907) (lf 1008913531129298998) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 954862088324022324) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 137998641618964) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 8781388847497343172622) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952352403462) (lf 1008922875703066708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7822338316140471222316) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 129752439291926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 16376332404) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 7527136358968959959068) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 1008905279020580916) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975260759) (lf 1130517868967493702) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3557007381) (lf 918829992434565166) (lf 3557007381) (lf 3557007381)) (node (lf 1007677) (lf 819741998834958366) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 9298122889031309770816) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 7674737322161552801800) (lf 1024097) (lf 1024097))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 1135012670488936512) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1130537656016338952) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160359) (lf 1135030262339436640) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 1130534358420930582) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277173) (lf 8707800033984021921814) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597587) (lf 139651063988259) (lf 7305793448880598712356) (lf 1597587)) (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 1135002771931070510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 1130537658029604902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835723) (lf 1144021518340046878) (lf 8707800052675719594040) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 1134992876326469660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 918834384642572342) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896665) (lf 1130533264412213352) (lf 16577896665) (lf 16577896665))) (node (node (lf 2080563207) (lf 98961281540148) (lf 2080563207) (lf 2080563207)) (node (lf 1400987) (lf 918821190637289502) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1144052852273938504) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 138546787188803) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1144052855092527228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130538755796418572) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 8781478922788425629716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 85766739353628) (lf 972891879862042662) (lf 10000375941)) (node (lf 1062952877763625100) (lf 9297933718055750565916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 819754093060210740) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 16846258284) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105863866925062) (lf 117660831776854) (lf 1071975471724216388) (lf 9961593105863866925062)) (node (lf 100617327796375) (lf 1008898686111711262) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 9298122883533751631926) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 7305586267904576503816) (lf 1040507) (lf 1040507))) (node (node (lf 3825393685) (lf 878307492667850806) (lf 3825393685) (lf 3825393685)) (node (lf 12953559213) (lf 9371954882630858309662) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621446814) (lf 1135030259721961550) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522845) (lf 1062968268711362572) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 1144026468625399884) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 9371765739143089799212) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1130504671472320532) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 8707908119275567382548) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 114362497499206) (lf 4764917767)) (node (lf 1466419) (lf 9297969746852769595420) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 918833285130944564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 936856485035114564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1712265) (lf 1008900885470511148) (lf 9003074071839315427408) (lf 1712265)) (node (lf 12416639157) (lf 6715425577628246376478) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 9298077853035035983936) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 7305739390291907379208) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478020865789331144716) (lf 1144014371850010678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1144013272673927220) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130485978969063432) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 972885281181564942) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 1135023662652096579) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 8265096202707324796972) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 828744803063103510) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989884648439812) (lf 86866653634590) (lf 135255500439656) (lf 1188989884648439812)) (node (lf 64325255864341) (lf 8265006121918684200988) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 8265096207105371308084) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1130531063107223622) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007679) (lf 9371765731446508404766) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 9372081002112122585152) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 972891877848776712) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1008911876090232867) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 117659019165768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 666609718919331852) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 8707601874500905631764) (lf 3424567) (lf 3424567))) (node (node (lf 128104447385737) (lf 1144037459110920259) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 819750794525327406) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 747687708499165220) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3277175) (lf 9003083047152732979222) (lf 3277175) (lf 3277175)))))))
set_option maxRecDepth 524288 in
private def p28146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eea888d11106fd11f68c884f101da117a239c47d08e50e7e1c4839e83ab067c0ea5201833e16ac90051df833e484412391de8f8f134c3e388030fa1489e0379132a3c7478c3dd52258afe4702911c5dd09e14886015871d8fd61f5c38e807e8fdb01d489844ab8fda1c7a254c4ab0951487e3b1855b0f1a1f928ffc07323fd48762888484a413014c2da9208a43707e40424727900a1c9a90cc0170199485e01c8084a42b164c8cd47f98ec6194c3c687f8a42705f4099519b88ee466a3c1c8150f060c125edc6cb17b548462d7842b0771483e2b78620a41b0a948f2520b8ffa02fa904d1af0c7647ce33e91f30ec5122e34782ca890f121c26b848aa40f0cfc11b43ad87220eb2902c55f0c41480e27384e1095d480615281d488230e4420851af833e46ba8ffc5bd22a947f62b5856d004147ee1c582af239647948ebd1d70f4d47e61c9858f0823010c20983aa8807104420184f0895312a427851f782fa04d223dc3930b7611ea8fac67f0af147ce3c68800a35f16d48d751f18bb6180a8f7c38900560e7a8f6c5db0c4147ae2dc8620a3370e448cd51e98e6e1d0a8f3c19f0b6a0abc0ea51e5833e16dc0ea51e390161f6c2a151e18722164c1d651df8f4e475c0e951dd82d200fc8c551db8b2603841c880430759476623b810ea3af1f5c3b051d589c210528e9c57d0b9d47462e0869b0ade189a25bc5cf077246643f344b5896a137c25b513d80ea44f28e7c455096518f631e859d0af147362ce847523391d661c88758878b0abc1e251cb8b6612441dd4181830246da8e4c7d70e390f1e0328084859b171c03483c685970b2c18882cca31f06748c743c5833e0f123fec75d0e571ff439551c78012001409851c5800a04ca1e2c5ab00ba07521e0c39307810a8603783c4853b0a84184829c8ff7128c1e047e18ab619ec3f088070ff504e626d84d506ea1b9209ac139002204d28e1c68922d91826072810c8c0b18242af86048ed31fcc3b451c18b52173a8dfc211049946f62d081cc88e711cc27851bb8bb6187a8dcc371058946de07281328fdb1e343f651b58b3244820d7c19d005e089c0d7481da0da41bc314906a8f17207418287970f15206615a88190eff200c3bf445788ae191a8d9c10d090946c60d3821900411e8602a87a0a35f0a9c0ea51ad8b6e0ee61c583b8a3570e2c03083ba8cab162c0d9865523531d4c3fbc7f10fed469e186831f046d4696023810ea34706942e28578a343189438b474f80fe1d3c40387188f430e2c1dc807f0f42201438b519f87ba0f446b447bd90061ef28cec391007a0eb2321c5790d8a190c278519b808e0eb21cec3890739466640287a0a32f13742778416a32b06740d751918d8a46428c9c3890b020f5c1ce51918c7e13c28c7c27b0b0600cc0d8518d8ce21b528c5c0e5021d1b9e29e837b0dcd1a6636185390d321b928c4c15106be04840bb518782a20d8c05c81788cdb1b0c33f86e48cbf19b432f85788daf1b0c1b785350dca17041a1850d0dae176c08b51858a6a46028c1c6c10a26198c36c51818d860dbc373517f892e45f63868744a2f745ec67e86eb19f545ee37986f91aa545e628b86d6822f1b0436a86d70c7a165c2bc41118222002408b5177834600ec2cf829103f6072a381c04707511c0600187030e0145d62f083ea879301cc1e447318d8619fc37284df0c8d12b6401873087930e4c25685c7079145ce2c983a6a2e316540f985d4a2df160c0d75155872645528b6c3750dc511ee25183c688e311c423d84f0a2d709bc1925169872616f41e3516784ce0b1a8b2c0470225453e0a9914ea2c7039409b46e98d861ba21e1c393078545861c881a3009200828afc45509e145762cc840f074d456e2d0804907551e763eb879ca2b3201c3a743c3894a0f0a8abc5bd2295455625283c6a2a7039c192515181ca1d5e022829502251c2e3858756811b0564046514f89e20c3c0b7514d87260f0a8a5c393078944f61c9913ca29314942978bdca2730dac1c24741a2721d02217c42f228f1c3c3a351458b36180a8a1c6c30dcd45062ed861ca27f1bdc586513d8b960f120f5c5c903d507b60d281eca27703940985139902a1f6289bc1070202008289ac21704b144ce1c983c8a2630e4c2e583c8a25f06942e581ec8e4b1ff439247b3902a1eca3f7c7fd0fdd1dee28584168e271c4c3bd512d8d821b5a3cdc8070f3544ae3ec87c3902a1f0a3dac7370fb51c3e38787b48ecf202c3b3470d8e1a1f1a894c79d0fae1d52893c517083944963bb88030e711b8e36186e2a2471e6c40387e8a243176c300511f8b8218722fdc2170bf606e411c511d8ad215bc30e511b8aba157c30e5119859e0c6412e5117834e06a41925115842e08f2889c6c1069a17f436c50f586aa43d2888c7910e6f202c39b510f836a0d1411b510d850e442e3c8877590161dd2884c395072e13c2883c453092d44161c985c300e60f12881c5eb0459440613390fca1ff0cbc1968a8ca1fb085c1a28324a1f7053c2838162a1f303c40a450f788a213c238ac7150f86125a87ac26105691d662ce83ac8c4b20143ac46238c46159c31247958e261e523b8c7130ee11db63f9876c8ed720543b550f388aa1212404c80b101143c63c790ef902a1d023a4c7df0e91204e40a8812a1db0c2416347118e221cf2875c3e50829) (q (ReplayFast.packedGroup 6 0x1a48ab44198832136420f4f438cb215e2793c36907093c86137845696ff087c2bc447f88fe0eba25bc5a90b0212da3d1c5670bfd02fe2a0819a817b1434368405b80ba480202bc7890e6900b67a68f4300ce44c405e802d201a015c0fc85bf010a07a4011803d006e00e4120805b017e108c5bf86af204902fe05e8f4300ae07e45be405b9f8e3f14790842300b6021c1f891ad017d015e806802d017a3d0c7e1805700ce44c480584230f45040e08180ee8f47404480785a901b20ee479387a323321e6c3f38f4b2012473480b8f4f8afe173a7a5c03123093d1e2c4839e962f3d1c58b812119453d1e092812315e53d0e7a687a9017a00b480690f51f8603648059001239604848134b7f9efa4072384cb7f02462aea05ec0bd201e403438486af017a4034807802d1e8e1c243d28f4b242a3d0c09f8f4e8e1345bc7aa806923ae18c47ab40bda01e00b480680bd00ce44c438481f9010a485c01e901f0d5e406c7be83cb027e3dea7bec13f1ef91c2605e806722621c2205ed00f20461abc05e4f77860e0b3a05ed00d201e1ea4811802d1f86402c1e580bd2006401490a813f1eed02f6806900f0f52408c0168fc32016108c88c80bd2035446690a9007027e3de23ebc03d0ebb164c1d540bd805a3f0c02b900b0fae1d843d3875d0e5616dc1de80d900ae3c9c04381230179408e3d48708a03740741e5901a985330a40948c00a043137c2a7501f9f8e0f2c7e24f298e96134a792c47f0eb11ea6034914c8f4b01a48b447298a7a0612391c5350a9d15461f3808c83d70dc488c40c18e0e1d82016d00d00ca00b40048023007a00dc39187a9026605c4810918d1e9a108c02d90271e4a07ac2df81e904820304394872b0f361e941dc85510b66408c79483f107393c9602d84231e4a401480f8087017a46b6394872b0f361e941ce855107714636032872322d2402a7a9c58f0ba91ea6032872322d200b401e87a920193d4635484889e973d4c1e58f508f53402c1e590088e4740343d48f4b0e4543d6211900a8e474084016900d007a1c8c5be502780b648e43d2872b017a021c793472380ca1c8a810c0830059407e79283f120091ea6032914c8e474534810902707ae407a016c0650e4600b40428201200d00b6032808500ca4534391900d0f52036401681f5200d00b60168f4ba31a402a3d4c065229a1c2687a900c805b402c800802d23963de41519162805b3d2c1c58f4d20023c9c0cf91ad2396021c01687a905461c240718136a3f716a41dc51df8b56074a8ebc5c3226545be7aa83d11ea543d680583d120211c8e032900d229a43d480783c703f21c8c805918d22de0a8c80091cba35a475c8de472380ca45341e381f901b2402c1e58f4b07161c8a876d0ed07091c8e80492152012164c3518722a31b108c7a6518587e2464a8b7c1351942063416b8ccaa2070b5c624502187a20f2c81050f58c72404240ac5990755202e2e988078d461aa432385788e473de47a690011e4e4064804802d033e021c8d783ab0eb60fb4391870101e60252402c5b922811ff605f87fd03a5200e151813488fb442423e4655833a19523ffc5af23bd1fce19c910288170e4420547f180e248aa3f2c2a7241118f61c8863c8fc701848fd47df8716472a3ebc06124191f560ce916e8f2f1b048c646d78dae46120b1c14f02c505ce0a8817282f305440bc46cd8d7a1b320d9c19d036506c60ce81b082cb053c0b24167829e059a0afc14f02bd05860a7816087430e241d0478d85a643d20bdc15102f505de0a8817682eb05440ba41d7833e075a1ddc38b0775074e0cf81d283a3067c0e846df8d7e1b7a1dec38b07791e063cb87808e971e5c3a5473f8f2e1cfa399c7df0e651c263c687088e3f1e3438f47078fae1c1a3d3c7d70f4d1ec63f987b08eef200c3bb478790161e1a382c80b0e091eb640587ac8f1320543c4477d902a1df23e9c7f10ffd1c8e40387228dff201437f455b8fca156a3e8c7e30ab5134e3ea84d28f9f1f4426947cd8fa6134a3c4c7cd09a51e1e3e784d2860b1e2418247858f0e0c12382c7850609000e38280028dff1bfc00147078e0e000a384c709000548ee2b78600a47316dc0308423077148462e183c0a3cb016c90851bd80c24792166c39305990a861c982a08b0f068c8de44578d8a115a0d7c587035d46b603091aca2eb0e548ba51798d8245e28c3c52f230d1c0e1c88702878701cc1e1515d872245728b9c39122e545560399154a2e316fc8b840ef82ae03ba323c6c50c8d08860d382208dc31b0c37046e58d861b920f4c1a503d10fae1ca83ea82df054c0b741cd834607320e5c1a30395071e0d181c68393068c0e443a987220ea21d7c391075d179636385e48dab1b0436a46d38d821b4a368c6c10da109ce0d4827288bf0e5c22f41c5834607120c2c15503091b6636086d887570e441d543a787220e9a0f5c07103d51a661ba86988dcf1b0c373512f80ea44ba8adc39122b5444e28b91129e97016c0308f4a8817102c1d5523786320c4c163423f88aa12ba11dc23b061608fa91ac069229548ce03492318b86452a917c39309460b32916c5db0bfd10462cc8410a2030dc4880473d8e7a0c143ef8788a457039491547638f1a1d8a915c2c3026d48a601e83c6a32317042ed857883d7069416181ea8ff7171c3fd47bb9016) (ReplayFast.packedGroup 6 0x16e42df85bd1c82381c12a8e2b100e358c06f8e2f232e0fc41e5808316f5201e030815902aa0f3c81188d8838f1e7471383890046002c00681af0b1e0c6c2758807008a38040ce858d038e390435485d50d461abc4058e451c92388c2eb863b0b5a4464385855a900f06bc0e3879d1c8236e4713830d09ca0c5426e831b09d61aa435186af1c8a12248a18e491c460a6c23386dd04fe320a3cec03d008e358c6dc85859c661abc5eb41c7801600342c7831b09d606ce2ed8806835f0c3418f823d11aa38f46c581b31c4e38cc02480471b7200f401181c71c6e38040d787552392358c2c281bb1c5601541ea807e837745540dd45859c6e358c2c283d51c5648c43148e408b0b38041138d6302ae05545a1813d25aa04c46ec41c78092362c023830d063e08f47008e3d044e36e418684dd06361aa436c8e45053e0a043658bb2837704f46ec41b39b1638f446a830d063e08f427784dd073216141fa841d0366089c7008e33008a36e401d8d630732008c0a984dd09d606ec3ce839d0f32189451c81c70b3e3914244846718da03dc5494a39808a36e401d8d6302ae055409e81431bb2388c8e3813303de0a8c2528e07237a38aa3cec3db079e4bd471b41bb8076358c022830d063606ec1ed8e370d5e28e414d41bb83762dea0d9c4dd09de0e6420e8d8b1c7a0fd446a830d063e08f40d9803b008a358c6dc879d17af050c7114a398d5238ca3cec79d0b3e4b9c0fe92f31c6d1e766dc839909ba13ac722848917ad06ce26e84ef073210746c58e3d07ea161446a8023061a0c7c11e8e010366012c3ce8a3905261b645ed8e448f3b358c70083f50b0a06bc5a28755041a1e741ce83cf25eb455c7154a3987ea16140a9811108c20e843cf870b035d06ce70081531472008c01c8db901ee054c0d987550f3a0e8407c8a38a5e70f6c5e752f187ba48fc73e4bd788ce2f5a976c5bf03d145860ac8155019923660668da491ab0c3418f823d09de055c26e815902aa38f46c591611c02089c46a841d072200840d2856d10ca381c8a581af1c561d342db80610c4a074c12080cd11b202e46d248d59c02089c0ab815911aa0fd47138391004215941d551619b1638f4186831f047a13bc0ab84dd02b2068c8b092ed00421074713839307ea38ac4c992ef879a0f3c71b81ff1ac54bb60ab815925d9407e0ac8155019a090480f52ed8392068c2b1802091ab055c0ac88d511ae0082975c0d704a54ba609181748f2f144c1a48796a5cf0a440e352e581260592971c43b09ee024c0b2925525a14b862cc859709014b7e3bf87928bc31b1c2f084f0a5bb069c0d28252a5b713ec92f52d9825604b401052d78a461afc0a784fb0f0d4b560f08206a5a70e441ca8414a5a313dc94e52cf8a3e148c67c52cd8e1e1f2217ac16f1e4a1062057c59d1e4a0eb4057816e845f139c27084b2845708bc17a822aa597148c2928b0ea16b42d478083cf21914b2628a866325894b1e2ee83eaa58b0d3c36a52c388a611b294fc51b253d4b060ec8202a4e70c2c18381db24e54afe2cf81cca57b0de412dc6870a721b9212bc25b0626095a95dc1d905954ae633a86e4a56f13f48c252b583b248dc12a52b38a6a4ac61bc9142a55f193414352ad868644b23b8c4d70965093610880b9049910c605c824d0ee210c215ec2bd00e244ea90cc64524311d963c1876504514aae3328298a5534a9412652a78d121b92952c7490edd4a8e2cf859b0db14a86108822ca53f0d3c896529b8ece1dd494d529d87c20fea94dc22d06020a1a94cc6650da94a5e2cb91f0899b133423652958cea0b2a949c1e523714a461d884aea51b028c946528f842e0de412c528d81320082945c26705354a263319280a50f085c0665285882e4a0e2cc83ac8e271c4c3e05281869a49fe28686d4a4fb0f841fb527b8efe1d1293cc59d075549de22c80eea4eb0794939c0c904a549c639f87c0a4df14bc05c817aa4db166c0e5526b836a0a62934c3e10861499e0368020a49b15849265265815608f2931d14708611e2e35f867904c21e2a930c5c70781497e07b8162a4bb0c4c11c446588ca1b323c5c78b0dbd496e13c878282cf0cc427e809301fa059a92cc0cb04b1495e2dc85d48ee31dc43db52558f621cea929c3eb09e1494639b872ea49f121440ac481008e2052926c56f0bfd492e0ec8252a49301cc8a652478b6e074a90cc0e704e508861108324827705f4035921902751e16126876d0f0949161bd853d0dc9490e5b681991701490629a86e4a47f01bc9184f4788ce3d1a255c4ab0b9d48f613a8110a41f15a490751d78b42475a8b7c04522dd19063208272a47301142cf8295039548ae3e28492a41b010c1d452098b4201241d745e3811645d2110c5e304414806012804f00fd475e02483ac8943128424e84f0a397091c8ef428f851e04328c6c581231946b623b8702a34316842054f25808e3c92205c043081546361cf839d09fa114c8c2c3fb0f621f328b7c1fd0b2a0a3c0e5511984fa4462898c07322ad408e2d88025204544662c581b0a1eb0f942f2502784ce0b22812c39f0f3e1c7c03f5023848e407e03f91a103a540763de87cea037167c0e5500580ce00ec0f88084a00713542594fc78aba452a7e2c03b01093df603380849ef7036420d4f578b42072a7aac31304793d362d081c8883f))) (q (q (ReplayFast.packedGroup 6 0x389a068ce3d044608d43ea8e008047054c0ac802280db049c03b8e3d02a605647158e410b5201b42d280238046071a036ce2b034a01b414780d10f410a3e0ab8159004600ac01083911c4d049e03b8e3d02a6056470380530b5638ac72087ff1b4a049c06887a1038f00ac0148e271c02104c11a80b481a303445be412780a60014011901e80ef014403b806d1c0e01dc0939023169e38dc38085ab00a2013403f87170c4a477c0e38e2b0c261e820e3c05100d63a046fa8e9b0fc6050475386a71ca9049e03b80d71c7a176c028807700d601b481181c723fa049c73e8e171be61f8c3928ea0824f408c03b81c700a2013400281270ec2472403f8887004a009c6be90251b31049e8118077038e47f471e85db00a201ac0368725024e38446f283c51d09049e028807700d601b40268127004a01fc38b91991bb21f7c72441c7a3b23a2c1ea8e74824f366c6c18d891b3a0f543f14077a04638ac093902300a201340028e3707aa16a403b8071051e009403f87a10e2e47248cc87eb1b4a01440388423085637640268e3d0b36004c3ef83bb0852073c0e38e3d1cbe3a3c74b85db0c7a48947494429839e071c00280151c7a2d0c7358e710bb6187433f91a2877716048e0428f8b520f5471e814d1aaa35ec14787190e2e1e6c8cc83b90776109c21484231b2a2d0c443918d1b210a3e6c1828f0282363a03bc0770e0300946c5407787aa16a4028804d00fe1c5c8cc83bb091a189403c807702aa381c40191bc873b16041ce4127a046014418f8315169e38ac8d3824104a6079403881db1c6e0e2c028804d0e1601fc38b8727233216a41dd87011b42361c6e980870176049c09488ab0dfd1c06028804d00fe1c5c8cc85a907760e2c3938719033a36946c58dd9010e1c0409380baa34f1c2c81191a70b4b2d3c7158da51c6e39042d2842b0f41469e03c902301c21c2c8d38051009a38f42ed82bd169e38dc713807f0b021c643cd839d0c420fb42ae91f0a047014403c806f01c2014403a9023062a01bc18f8253000a38f47a38b431c0e39043858051009a16c43b091c900fe4bd671b83db1c4d16c62d881d3048e3692147c07f24020a3a811c05100de01e471b80e11b1601440378da500ea381c0268e3d25f2408c97a8e40a5f30f6c71392f78812456a97ac31500a201bc18f807504a63d1c71e52f38082166c11a81c89853091c2158c2915ad4bc618684dd0c0a180c2cb86d4a5df055c0ac85710ae60082973c0d900a11c962e086208e370254392871aa5ab0374028523d82ae05640d2807500411d3e3a791948ffb091c2d884250ff947f60648050a3d714c40bc51d987a64bc28cbc5c72265463e18a914296fb38bc2108e2a969f38dc1ea8e2a95772df45a780b9157545863c8837ea04b055c0a991d89e971ab436a41b38b1e004c00a831b09d616e40d94f478b8647b273cc3ef0f11398e2a6844e877b048c1de4e458d0e12ba147c15702a6009c385828f1af9388e25987a89473166401e8a389c431a3c1644bdb8bb647aa4a1c31f062a250a38fc58f0bb61c7c3004bd78cb2191a5bdc6590da9250e12a9160910f00940158d908f3f39e41e78e628e3f0c3426e88d48e1700a40128d86857b166415e44ef808e182215ec40923e1071e0e385c50b8238820e3cea70b92386a0ddc055077506be2ed91a282bb389c5a18e2e80a3071c71b815d057a38cc0d7831f061a137402884ef1ac60f6c1ee83d51c4e38bc7158049008e102411b8db9074e11d40dd85670daa181a277c03d1c4e0f5c06f8e2e80a3071c71b815d116e008c6c584ef02a61374028803d007600e406f8e271c0236e471784171e960fc43cf870b036203dc5424051838e38dc0ae88b7004638cc6b1805100fe1c7c4438e22916f16042c18e2700923802443c8870d4e3922443d1c90fd6169c2e74799837e08da38fd1c90fd61c648ac871f1c4e16042e785a50b5239049188e2a8e3f01240238e01231e36e2028c05500a601447158e071bb2172c8aa42bd82ba008c71981c71c6e06bc0aa857b0aba16642cd85971c4e380472287991ac6012c1ed888708c20e7c3cf871f0e164464711807f00a6014415e48879c6e358c1ed8e0102a6221c3aa923d0361221e8e4807f00aa014471591551bb11e667228e011c4e0c3426e831b09d600e46dc8489053e119c140808316ad05760ac8157116e00841c98e2b1286071c71b81af1686389c1e680df1ac601542c08d8b00620574230902482bb38cc4a181c71c6e06bc5a18e2702b2055c45b80211b162dec72283931c560f342d483931c5638cc06f8d6300aa00c421b815302aa15345eb8db908ce3d1c424888713b61e643cf815d0a4a150c8cc871f0fb20eec90090ef25d12f5e0ab8153021d22de0d789431686389c0e38e37116e0f6c06f8d62916f068c0d280df040e22da5bdc15702a61ab471180df1ac6050c0878db89687166451cc4090755250e0e38e370c7238ba46cc30d09ba23542ff41c782b2055c0e388d900421e740d78e33072638ac1c88e270ae2163c18f830d062a137418d85d50d521a8c35786d51c92388c300823722e24bbc70382c7054e250a46cc1af0b1e0c7c18684dd034615cc11b8e330c02235635486d4900f198c36a479d82ae05648fe41c7838e38ca15ecdd9057a381a0e3c79d1c4e362c18f8315038e) (ReplayFast.packedGroup 6 0x18e476a52fd800a043a97dc29b008a0a620e4c1c90da54be6298836702ed4bd61a486710a261b628f5c36723d54bc6500860f13954bbe39f87ca9ce339c45ba52e989be061204ec21d013a1542972c35506fd4b8e0928121166d4b464c286ef14014b160d381a504a94aa68259007044e3caa953d27b056149ae2cd8600a4cf19e436f525f867a44e292ec3492531457e288915ea4a3445c28d8153253e386c2ed86e6a497145c8bc85f31c35491e3a2923d895a0522740c3731d0126be4d789b30041484e0a991090a3226ca902c375254d47fe1b982c6916f099c45b51fd842246e28fcc5030bd21b320e4c2990b3607220a2c745095a05128fac39b08d213441fb51e58072043a116cdd90459477e0e782c6a3b312f487951cb8a760612097c53b025e06128dcc6131af9469e0e782029db71cfc76d5193829e1cf2115c73b0ed208aa8c8c4530b5f14ac2d7518da4a2052a87ec50121f945fe280832d21fb03e40b14e1b8d824914373853d0b82386a87dd25d070943c61d79209008608da812c56b0ae21872337c3450cde17e43695023867643ea80fc45b0d0219746ca4ef7879a3bda7a6c2e707093b6e40886cc9d4f3b6c3658ed69d4301940984e9b863208da74bc6eb14013a4e3be87349d1f14bc6734e8ba0ea41c431490728e5b1df43964d8386f2360a742c68924893a06347812f059139f609082b4821314540844e758a624622738c2d716d139ae8d486529cc704640bb4e5f865a0cac51e4e55a222057a724c6750c161b7a720c1b50475360e30d86191b0538de34481390da938ce30591c29c57199438f41bd8cd206f414e4e27a30e350270dd109022d385e08c82c49c2306a46c44e0782320b2247cc345038219a414c42b38bd6084411440b3816623e2122c301048a0aca6fac15704d243f26ecc7690e7536e605b83bc83d301c40f44da581fe04140104da38a5e46222c2c4530b0936862ae92049b3b0c64185831f16fd366e18c830b0531366665e812315f53656135864683930a6414d80450391364646f88e30af1363e135865d0e61362e2818507152d362613480209b0f19a43594d83868a43f488b826b0af135f68c38363255123e628c816e8d2f1a5c47c4b7fa22e2dfc1924d7b86b20d5457d4d6386ae0d546024d55825205ca5bec325222e086c2bc4b4fa1e20dfa55dc043075d250e92287250dcd2506305853d06f61ba2084c10902dd23ee30d857891f31a4c2bc48d98f1e0dfa45bc373064922ae094852b02ed22960de820c910f099c3d348038d061a342bc42f58a320bd23fec0590ff91ffe19b92e2896f0f3425b40af8b3a02ba3fdc51f220d0a3e2c5828e8fc710ec96847df8a564ba23eac33324bd1e9e1a2926a8f4301ac909479d80a6472a3b0c3370e2d11fe1a4847e88f70cec23d475580c2491a394c065236d0eee1c987fa80bf017c3ef42358b3608d2146c28d07750e7e2ce839e8e4f01247a6471f8a364b122c3c0490b0d1c661b7918123221b9238bc50525c91c2e282911125c91c068ad8411046d19b6083816e8c8313fc07c833b02c518f60ec91b88b6314d41ba86e4815f0e9c28c80ae8b5f45fc0bb45a58a56048c0bb458d86e2492a2c2c3e109fa134a23fc6650da5022612a82590112499a23dc50702c910a62fe9178881f14bc37286e106a6182c9318178881b1a148fa43bd86f61ca211ac041046a073217cc401081e13c215cc597035d0ade15c82f9056d0eee0738640873f011c23f431b80ca458a147c2810361071e002914a836718743439260807f10242ff40239c66008c01f806925cd057605585fe807f00fc011c0231ac500fe97380df007e0c54033831f00c6094c0aa8e2b1c5e36941e88081157500fe01f8e36809f01843ff403f9c7a163c011803f0b7e17540fc8d62807f38f42c7804f0b7200fc38f85d500a208d4357812781b2080a027ce3d0b1e008c02740d1806a16348ca404f863e0c5412a831b09d6358c7158e411c0e013c0688051128600dc6d292ef0f3a10ac12385d511f223ec40540d19c560184720815500c601946d285b11bb210ac123876115ae1e9c1de407782ae056445188a50041013e2d785b71c3500fe00980150b1e176c2dc85790c3a139418a866c804738f402780231c8216e42ed84e5062a38cc30e86a30dc9008e71e8023024e00fc03b8e2b01a216bc0ae4023804a008c6c5415d96fa1e82093ce3d009e00fc5a18e27005601dc71580d100aa049c206805100fe1c5c7199199036639048f280d71b49049e7318e3281a30f3c1e9815c80ef38cc03b80731bb200fc02785bd02ae054c09e8db9021e12f41e04077809e0e4c01f923d02b2055c0108e3d00a24bbc8fc8e2700ee38cc7038315063611ec8ff8e49059e3764157894080ef163c1ec8e2f1c66103446c403f800a014401f8db90b0a013a036c0cf00a1013e71e8077009e104497a404f9c6e01dc068806d0086010401f8e011c4e22dc6dc80cf1b4a013c03f87190f3645641cf80fb036101b603b80d1038e01b41c9923d051e38f438c879b024d071e0368393247a034403b815302b202d411181c70faa1d548e4828f80fe014c02780cf1b45071e71e815902a602d411a8e0081a301dc0118e3c80db01dc71e806d0bb638f47158055004601fc38c879b22b20344978812787da10342098e2f2326)) (q (ReplayFast.packedGroup 6 0x50145c98511090e120407884e708aa10745cb808f0a3e05a451693b928130584a03c7b50a8550169708b831736112c0c98a2d171a148427a85430fb61cdc9868b5d28070cf49ef8384a803163c2c986a323ab113428591d50a9d4b861a186d2a3c713d428f91e3258543ce28484bb21e5488e97085ff0d8e488a9ffd02323d205da9fec7d523d21692995d2a1248a17cc99553fb86f21b8a9fcc5bd078143d62f990f4a37302e48dc53e78666058a9ecd3e707b60f54829524b865a4f626c5c34d249535561af8d54851f13e46c5403380660a3a96dc33325b54b1618f80230bce0c3411e4089a58a022294dc3312535202e2e8880a8e170cdc385533d82ae4cf29fbc68f095d4fd677683d71e114e8614c8f25052d3d767ae93a120614fce19b8164a7e30c1c16453d9866e4f629f7c5230a4a147c59d53ed8b3a0eba9f5c3590b492aee2e585788827104c55d53e99dba0f3476f53e7a0b20f3c83153e5a11e0f3c84c53cfa79a3bb49e78f08a7c73b5476683cd1d9d4f8619b8162a7bf0c441838298a7bb03a408753d383464f4a9edc51b0db14f6619d8bca82130d1c084410388b2040a9ebc3db216522de0aa88b6a7ab0cb40b253cda79a42ec1e790cca7a7069c11c53d1a79a3bb49e7c3cd1df14f361ea83db21554f2e27b84f519b14f262f38022a78f456c1d387030b3a0a729e2c4f909ea33c29e1c4fb09ee13d454953c186c630229dfc3471c220a6c14c81a31b494ebe0d193aea77b0eac0058578a77722ac4bc410384d2040a9dcc4f909f628b29dad15b27694ede27c84fb09ee2a629dac483052a12025bec34516f94ece27c84fb09ea2a92374c3070dd14ec664d88ab19ed4ebe0d28202a75b431c86983d51dfd4eae2cc83a69577166455d526786220c1c14f469386ea1a4c93353a98e8205da9d3d1330ad2117a9d2c4f909ee337a9d1d0ef2311362688b8d8906494e861239074a73f3cc4113900e9f17412476981431f154e767e98ed3027a3e2a9cdc51f09254e66986938ba3d222aa980c36302a24e2a32dc65b260119161bd8644a543144c950422b812617b41158760a72f0d6c1ac8b3e8e2f024c2f68716a72b064c52e539387063f2a9c8c3630b4909ce0aa827303094a5e38f9297253d4e3e2cb8602a60b098419980f71cea4c1414152a786ce0484953538d8c921b52953d2a71ce94e2e877877d0f0605cc12182b0a71309849af52e38b1e165c3594d99a5c6366273ec35f1cf94e1e2c79120a70b0b940ec92370b194e0e2cd81cc84e709cc1924221802e09b411041bd85d606f29c0c515090549461bd81530d860d3c92842c186f63a1412d813684e70b04139537f8c6a3c0a3c6c3550f19492e2fc86610da53e4e13e827b1f2519160aa86c3222e492a139c0eb0c8a09ca9bec26122170d7c885537b829e054450e478b84221e2a059c34b01654c5609093148cdb192436840ad8a2a0d2c056866ca6f305bc91c8236a6ef192499a4aa381ee2a8a9bac53b239d05160a28176a6e71a3c099537186864cde1b49336a6df098499a536d8686201a9b5c329050d4da60228236a6cf33bc07d8286a6cb0e6c84546438b8e190a9b1c0fb258539f63a2877f1cf94d861af836719894d7e10883310e0939f613082d51cf94d7619a86cca6b70b9431e53598e660a1a9abc2d5050d4d56056816e84f31d9c38282790451477e34784bd0d6909263a187470e0a1db412f91df049102c60db80b096f70d345bd535385a62d3a9a8c34d06494d3e37c8b74a69b0b94163534b87ca1c923c6c2d30f194d261218782a68f08dc2ed859b0bfd4cd619993352619386e1bd86c302aa445c70d912ca6631a1c9985345a3d21f529a1c2d50569386e2fa8e1a8ef30ccc0a787730ef21e0c38884cb0fa9449689287d48e7b098439e527b866603dc93d87d4816302c411b534186de4c92957c333261a4494957526784de0b1a40cc36124ce19e40928818a67f0ddc2b685730c3a4b1299ec6c504e20c92933c52924cd091612286dea677179c32486cc850b09841698284954703ec5514429869a10a299cc1a3034a081299bc2e30709201e2898806a66b03f498153338c1e30aa998c4bd239d4cbe1aa835b19894cb60918148a6574c8420653298de634ca990c51726414c9e1b5932585da0e12991c3430da94c862fb86610da13d0e28b91790daa17cc2fb8f42a63f2cfc3798b0aa63b0da41708384a63716f42bc531986120b22950c6630da137663798c8c825f0dcc0974717a542376438b531384c21cf438b4e4986ce14c41b581d905c24c4c3a4881b070a0c2418582c71c920952989c2e106ce14c48f58177016e0464989858ca1db0da434490eca62f461c5ee531586be1df487782b102e6073c05b8252a6270c6431e523da47a1ce2988c2d319894c3e3798ab08f170d7430885290f1505f60ec9237257605f42c647338e661de20e5c59b03950afe15f8252a5bf09b419241cb8076072a3c6c6b90f194abe07e92ae8d734b7c1bf46678cce1ae2986c3330a0203f40b148ab86be22aa985c6850ba94c2664c93078de633127abc0491ead49ee39c87770505442e094852b056a49ec0bb428586fe442c14253058eee1d12981d125050d4c0633385789db7141c19d8edb08f5195e29881768ca30e5c1c884808aa7195c2a9865091f7186447d52ff9da2) (ReplayFast.packedGroup 6 0xa546ac814307390a56215829500560f542d480550d76050c6ab839d8fee12dc3f487e70f3646642e7839d037613f4229846d07c2149c80e442b8b3e1b14360867308c21fdc89185ce854705f47378143028239946e08de308f245420bec3d50b52015406881ef05463d3c3f3919903760ee42468e4d0d8e1b0c0a181411b82378c3f8807101ca46dc09b87a102fa07846d48627085639b2151c3d500aa00ac38e922481a338240278d650eaa19f4068875b0f360a8c2bf86ad0ebd15fe3aa82a31ff21d5406886250fce15fc1ea91c085471d542bf83d501a218943f382a30cf915fe2bf8e348ebf1b1436082910b3e19cc2308e650b9f16041ed91ee8aff1d5433e85cf21461d7c175857e8ebf429471845cf8cfa1ab406886250fce1d542d58ff91c520f6c2e740d18eaa19f406883dd07b60bac7148e310aff161c024c04906420c3c3af457d8afa15fc75192f71d2903463aa80d10b56014c71485812442173a068c7550cfa428c06885c31d1103460688e2d0547489472385a10d8a1b04148867308ea38d2068d0a30b56014c0ea82a30fce1fac8cc91c90f3a390c2e185c11c5a392c8fd83c51bb603446d38423240238c48d08d8c8f3b1e746d387eb2392014c03f8025019e36323e9c6c706420c5c36185c3247e094c313475fa3422d0c11e47558cfa07f471d40d1a332034424691f68cfb013c10585d103461654325867d0d8e1b1485185791c5a38a41e786c10d86268437589a28cfb013c6b2464b8d8e1b141c9931a83e316f410541d19c2a383c97b8e1881c7128c34d40c19af23a1c1e78e7280c3358470983cf1c1d016e6b78e7b079e3992027c04f0eaa016c71a922f00c2428c2e08e8880c338b41e68e2880b701843aa804f03f607c427184e90182425c25c8e3501c6394c0e88e2d079a378c7078e4d00b60a94248854d0ebe04fc26187d31b8219f423c863b1cdd074674383cd1ce5038e27184e9097200ec187831d0b42475c1d591cd08c211dc14d81cd0166038c72d8dfd027e3742071c30f063a0a6c18b82c501c638346f08e4f1b7e0abc2488c4701ee29b2071d09701c6375c7098db71c3e0aa4248827f188d038e15380e31bf236cc6f3857f04fe18ec3fc91bc81c7016c3af87d301c6124409f8dc481c70a9c360813f197e311c33e864b1b9d030603084e309d2388c0308755009e07ec0f880df00d20e4c01d86c7064213b418b86c3063a13a40d180d901a6094c046802101c603bc86780c103a2364a060c38907ae37ac70a8e511b2e36ac02e805b033e00c404380c09b27383c6c98e611b5239b404387fca19f16848cd4e898c5e390a030c061078638d2030c755009e07ec0f88e892232433c8eb84a708ee018288cc317063a4464163831b1d120184867c0df1ca7394c1e883d71cb9394e73b83cd1cc1018684b803b06420c3c18e85a123ae0eac8e6846105360734055823d0bce28e471683d11d32433c72980611c2a372474a82a70c76075413f87f8a2334464744ce7b07a2037c74451199c5a0f341e89119214638a288cc68d0aba00ec190830f063a0c6c34f829b039a38a47188a39081608f2867c57d0afe3fe474a8a391d451d560ff8e3a809f07fc71d81f103f6013c86740619c2a018473b41d18b86189a027c625062e0c747048e250b56013c1638e4b054e46bc8de81d100b238b46d386c3247e32a472186171941013e3128e2500b6376c8cc804f079238b2027c6c30eaa46f40688241054612348e88e43009e034c6d350cf83e207fc3f38e3b1c1216ac7a78e470b9e160471491cd1c6942963188e2d0b86390a851c6c70d8a068c1c885a10af1425e2d485ab1c25394e7298a391ca13fee73f8e67079e35c27fcc5810afe39ba798c59d21e5360e17491388fef16041e691c08fdf16e42e282068f8f0d64194826106fe4c043c742bf86320afa3a9c0f9247a43f23a8c0b923f9193e3618d828be30d2428692988b6f0dbc37245578242462416a92468aa722b445882d3114d06ce3e3849a81a316dc8d540358366107c01a86a320c100d6351869d0d4a15ec2ca858f0b2603440d99057006a1d443f787530fee41cc83b9049201e0f2c13e90690d96154c327839b0aae17c411380db1e6100d6351869d0d4a16542c99057201e00d4824911920ed06ce2c986a320ae1a8c2dd86a50abe163c2c980d1212e06cc78583cf219e0f240a08ff883671a8c76986a30b761a942af858f0b26034484b83cf20c20f240d9862b02823fea84bd0a3211a3b8c31583cf214a06cc84b50c1876633a2850d00d21422e061408f9896db111c9b240d181a2174c5b690c10ba6163c34e8b830da2143437e8b80a18303442e986f916d90e862849021090103462e985930b1e1a8c06890c123aa0e8287dc01125f92e4e19f90fa87431a8c34e86a50b2a163c2c985d301a243042bd83ed172641dc1d0864d0dd61bdc5ce8b5b22530dbc814c33d07090e863659029214600d488c9129074143060cc90c10bd21bac37b8b81173a111c3438b95089e49845c583b32195430637b8b869727430436590bc81a31a742c785d30b26165435286a31726066406850d78de22e7a068d2e117122e0c22780d0969317b45a440d1888e403486a90d72166426c2f6827d073603448d485529727174c34e858f25c22e0c2c985950d4a1a8ca008b9b0896)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec2f788e28ca30bac0da829c8c8703e44ed4629816e05d2313c33f067a233448d89210c4b17bc3ff461d81f25022272c4e525aa153a30ac6f310bd156e02d855b033225a22adc05b0c2a005496a854b0ab607cc36089a30dde268230ac05b0df21bcc4d089a30bb3143439145d58bd217ac46b44b18a6612c22ddd0652016089c796442b8dda262a02dc3910856016c2dd45cf81a63d8a02dc0df00b516ee83483cb20ad16ce82b83cf20c1168e37e85a28afb0484092888c80b70e4402d842b079e415a215c39320c10f1619f9138870f0b9c894405b80b60e4c1c8838727a23be4784869d0afa0f1437b842b0766273a1e2c3c50766272a2c4c57f1d2e27ea2bfc6f10dee281a2bec57f00b60e441c985630ad64f4478485d5070e1aac77186630cca15f42278563003e003421481cd1d92044c75a827b0de21bf449c8589122515f61c3856307220e4c9e88f090cca198c3558ee30b76016c00f800d13b624b41cd89b308520734764827b02263ad2215c6f10dee281c21589f0878b0e4c1cb89eb13f612bc375853914010e1e1c98ef9070e15f41d985b3078a270a2d9c57f00b6113a2d1c6f1132115f61c983871df20ecc02d89cb1e1e16ec2338eb508c20e4c1c38ef9076615fc02d857d0dee273a2bec01f001a1c7c08a925d0a2e113a1c3c05b07220e4c2b5856327a23c242ea838713d615f437e86f712fa27c42c4c343268115f64fa85710ad6271c30e85a2870f15ac1c98f0f1df216ec02d8571072e15f478884af0a72187478692f10c7616cc2c483870de2207c3f0860d13a115f602d857f089e15ac2b886870afa280430e85a3139515f637e86f10dee15f450383430a2e1b522e4c9db0de2279a2ddc3911dd915f64be86f1132210ae29c842a80b70e441c9805b0afa156c2bf45a993a21bcc4b8455b872a0e5c2ad45a38c1e3c322bfc393072215fc7768ef907963bfa2bfc393072215fc1e983d9215515fe1c9839121660f3c863457d87260e443cf8d6c8aeb142c969455b8a96151c27844ed87b63bda274c5710ad6158c2ba8d911c8224b2271c01f002a003400d8439087e26ba25bc33f268111d619e8d8288570e4c1cb8e44878b144432843b981e2408a1cec7b107ed0c8e1b18317831a224a151c739052b1ef4235425d888611244d341f38d8614d488441dd8c92179c0478eda83af037c83441d18bb6177c12c41bb8aba159c301417d81f603dc514405596ae03e4511402980aa00a43a7413ba7b24f8a071c413073e05ba068c48324f21212060c4490886340203ac50d2645018e335829a80c3056c0cd403fa27a1f4a013c03f004e1b043618b83170a1bb4377924280bf1fec027d12b0a85012630986111a1900fe013804f0092165402f9257007e35d4030862b1ae5018636386c10bfd00fe02f915b007e0124013859524ae1b1c36083cf1cda17fc3158e68807f00fc716405f8092013c01f805f23ae016c35180750a9a130c24686a90d5e03048b8806100c635a472787e51d0501d601384ed09b6105c979841480bf013c01f805f1c5a018e6b283cf1c51017e02f8049004e45bc91c90a3242a16ec35a405f8092013c01f802709b613a402f8f571ea2016a02fc30f09b60c74274866b090a1abc14d404980be013c01f8ffb1ae239fc1e980491d19017e01f804f233e017c1ea83cd02fa359a02fc03f009e467c6b48e7707b6012472e404f807e38b409d803f01be01d4729806500ce018c00a86c70d8a068c027859500be15e203ac0df027600fc851806300ce0194716805f80be376c27183170642094c3618623030a0c742748e3b1b4e382472185bb059e12e4614405f87a238c2027ce6707963a3201fc03f00be009c068403f81c6013c1ee81bb0726009c36384ed0646138c26d81a300ea16847ab90a323ae00fc32182750b8611840e8862f1d3a3aa423a8ea50c76194c3fa8625078a0f0c6fb41d183a218a470e407583ba383c03a923103ad07760e787d303af18bc73641bb809e38a40138f5723ae19ac2be405f809e359c85185c31aea017c6b8863102fb35ac024c02700921c9a027c3930d8e0c8427686c50646138c18b84db0d860c740d1838901c616041ed804f007e190c2bc85a30b8605f4026807300de01a41df8d5f059e09746ad8d611af235d41578247033e300c6008c0903ae185433b921e82fb038c1ed8d650277009c7e2404f81c60f6c2cf859b0aba16041c48317063a0a847e3804d00e601d40348d5f1ac235bc6b98d771ab616ac3e98d750bb2091c09d8d790d4e0b14027413b833e18ec157855b0ec6075a071c05f1c7503460348fc480bf068c2ca864a809f1b1436185c701c5009e0138e2d0346034401f859b0b9607cc71d8e3f0d8e1b0c314861d1c8500fe36386c507262aea013c04f1aca03440f98e3b01a21b1c36285a907aa05f41c885a12346009c8e9805f0d8e1b0471f803f1c61017e3188e42804f0a54068817d214617240f181e103ba1b1c36285a10722468c1ea85a90fce46640dd848d0fd6472401383d50b5201543f39199077206ec2468421084605046d6813b1bed009e02a807f004a009c02f8119026e0a8c07291a11b91017e1ce8d9f00be36121cec39d00be468474c439da34237aa151cd8122c6361214ac0d103de38920bec0d103de38940be83d50b52015435d82a30056) (ReplayFast.packedGroup 6 0x158c20e86028bab175447385ed137115ae812856b072d22be29285428ad740942b5854d0a9238bc0f9487781e2023c0b04717866e1c5a438c5230a4a227a413c34307091fc62f687fe8c4f156c00d805b0afb00544d1456b8ab6006c00a9024883b145c3004397802a006a02fc12500bd05960a18f72802b05941bd825b02ca3a140b2837b0a7a15c42b5801f002a04dc0c286e7019618820b2c015003e22bc0988397104e059443b86270fe21bf449f891312e215f420e82d5088621c2457c1650ae215ac00f801506ea1a2412d86e30266188443186fd116922a627d87b490e31d0c3a290ef0e6e12b43ec92db0292150c41d80f109ee0d3c3f2896c90c70b9495d4859865a1d4a1cbc393072e14e434384b88afb15f44a8812310e1209e0b285410c4e1fae715819a8c4f1bdc466441da312235c1ac893e82cb0dbc35d836f0326209c1c2834302ca1bdc42c416586de209c1c283430ae2158c19f8601064e1fc41ca839109f61fac43185430fb61cdc0b2808f083a1f5431347eb8fd613ec1b78827070a1fc4288825d0f6a189e1a1862712651fae1b78827070a0d0c00f801504b604cc3f386f70fd5218e1ca8391086e105412e482786de007c00a825b02661f9c0c982ed117e218c457882711520d7c27d93fc91af46242d28950919b1bf44c548778dfa21da424c4fb09ea212244cc3930722226485a83cd118b0f54775489987260e4485484ed2191224e1be819a911b43f407c918c89d3007c0068391072e144c33184e891030ecc2164853869a44b240fc60b085920361bd825a8ff3135492e47f78e82461a3fac0fb23c51fc6290852511011fae4e7895d1266278444c85210fd303ec2ab47b58a861ed496d47418e82150a3f3c37505c61a2498c93368fa7144424447a186c64ff238ec33d06de190a35dc33d0c870ba41c2460781ee05222f7c08f27e516268c383e1017210ec931447988f205ba274c797021a122226dc807022511b6986927108d90e1e9f58123248d0c5e10882e7817235f200dc2e710a60c5c1a78e2b100e006a18bc2e710a627ec37c87d282db10f494e401b869e146c0b685710ac6007c00a800d0036044c3f2816f135e029c47186030bda3e3a084c0a902110b9e18b82e686471e5c08742e785ce26143798a010df227ec0ad8387064619941a484db1c6e255a26dc2e7130a1be44fd82d7003e0054006839100361e5c92e89db0a2e26bc2278b6d13350e1e17389850df227ec3798a0102b60b9c4c2816d003e00541c3819b06f63a14160825b12ae3dac09289ea870f0b5c16c8957125a099c3aa431785ce056c35d86a7062e136c500431785ce1bcc4c242e789d20c5c4fd8343070e240c173892d02b605b42b8856b003e00341c289cb0c420da4309810d12ae0b547cf431793960e1c481816d20461cd48779187062d0e1e1c38a0113960dac0b6801f002a0634449852f0b120e14184834313f6408c39a90ef2312255c34c81330c7a23122c4c2e7070e28044e5836b125a05b412d82e313d606344ab85270aae224a1c3c36b031a224c2988367070e13a617688c4870f0b9c496816d070a0c241a189fb0a0e4ffc9fe8119024227ac71089568647007c006810c85cf0cf446282e722720e1c50088c505ce0cf40ad816d003e00344818323263a0e144ab818d0622224c298812127fe27ec3cb810f0ea90e1e1c388c489c70dbc12d446582423daa0b6c16d10a603dc49684651189136e922819a88cb1c744c280f102da214c32180f70fd224b20b6c7d30f42146c4fd832f13961e8426d84d524260f8428c899b09c614544ed839b01f6146c4fd84f30b12061c0b6889302a214bc2f7822308ca179c27488c488cb1af41fb87ab0f621e2440684648bdf15c42b18393072217bc30390af216e0f5406f8ef08f4303c42b8856307221e844ed80fb125a0d1c3f2816f01ba26cc053899b0736272c71584e30bde181c85b47a1832626143d080f1072e0e4433184888b13162400a800d010a162407885710ac60e541c883971336016c3f3892d01ee03ec42989db0a2a12240c9898505b2036406f816f082e0d3c1a589b30c0e17bc35686a9214d1f9e07887e7130a064c42987e90c851f9e38e88530df238ac4fd471d86fa03c42b88563001a0e441cb801b02b6190c38e89fb05d619ac244829d25a2135428881b5240a26cc05a860711c6255c2f7809305ae3ce22c4c0f1118a1624429864301ee24b43f487e713091fa619e82e700c70e1418880628fcf214c078864301ee24b438e87a18df227ea2c4c6bb0326261407887a113b603ec49683470fca26cc4cd839b0b111f9628c80a902dd16263d089db01f624b446282eb068e162407883911dba3bbc16b86a92516255a3d0c0f1072e0e4428a84890f3e162433587a1125a0b643e9c193130916260788391072e050c35d858913b61454244899b0d520e4c1c886ad27c9162646286bb0fa603ec496834708c203c426182eb05360c4438f825b0b111f4e07d892d02860e4c1c8899b0d520bac9f247a18d521ab4772479f87220e5c9c0479d869e05ba3cdc2db1e4d19de19e86768ebf145c92e47558cca1d3e1a4829a8e4f4fa41ea83db21111c761c883970ce2144c24446c7872a0e442fe80ab224d1aee02d899a8cfb1b040a9851b221119de13382db0535194e1b482c48bdf)) (q (ReplayFast.packedGroup 6 0x914511c36d06ee060c47982431e8909161a981a51f02004c00e813110e6223c7b5836b0a460abc1228866940f0ccc07b8261050e4cd43b9897321de0db473a888288cb004c00e898706da04c42328894940314e499849fb8d0e3e8a152c01d13d60b1400982a5026227c41b691170d821b0c4f882d5126a24bc4fac1910dda24a24f8c2d505ae243a152c01d001627ac08682c5034a069c0d489f1054a0c9416a82d7121e0db443481211ed10a966db82a51b6527c609f82d513d60b1441782d701f2229c487892313e24db449781a7035237c4192836f0dd624d24f8d36d125e130449486ed268224d2162c1a50016004c00e815502a627ac08682c5026227c44fa89fb10d204846ee8dd51b5e0a9c0a18dfb1aba37b491780df0d4637946f48df307a224524fdc01d002605541628131034a068c4fd8e0b1c0a37746dd82af0502396472b869d267127ee0d281a313f609ec6e982a51bfd27ee6da82a51b5d27d600e82c50016054c4f5810d062a20cc48580f71b760b641c2893a93e300740058153021a209445388ad01ee0b546dd42c5862a05540d28013003a06a416249eb801600740d481a305320a5c335810e93cf06a40d192ab121527860a986c1069e445a4edd14b0969274637788c8939f1494298852f1a81272e37a86ef13ed0b1616289c7a6e60b1a4e1c92f05b2261a4dfc261268526e6169937c93671a5c8b649af85a64dba4d3c43d24d105660ec916680db055c0ac802100da4b724d1c9a31d823f840a18f709347268c75981411f31268e09f813d1dc1268612c81af04a5266e91e9022896714944544433876610ca11fc455047e44142594997843e43d24c9c6850c364fea490c4fd23e91a5649086e48d231a54348853e93230b644b8498ba58608cc2d240c1842e03024c2c217226a03061299115018208da277c5350b6d120624284ef090125f628d929f0e3e24b49c749778a1a14cc2a792a10cc643cc0be8047168525c61ac896da48e05da4b4c5350a1a1b94490914288db140407e846c92c7048c8c842338f7a1d12118c23104660c921d0c5090742153c26f84ef090925764ae86eb0de62dda4aecb9f0df22de24abc5350c45254615482a5206d24fe7ed82a71f91137636a84d509ba1b9488b840c8e37021c38d9200926724cc49cc6fd0dee2dda499d34f1735072633281c8925b0d345bd8d8b225a17d429f49218b8244b42ed81168b631a242d8491b8bb6170c29f49139e6a18ac79948fb8a422cba475c4530a3e125246ac31d0d820c3c01382970ce508fe299823e913f14949d485429133010c20983af10e3167436c408b8bba022c1f5400d801a4caa42fc00d2779212600693be907700345be480b801a3842401c00d1b111e7e0068da48cb7003432d479b801a3d0a38cc00d11f5193e006864e8dc300345bf46d7801a367234bc00d0d2d02260068088881b003420641af801a06ba15cc00d05711b1e00688028cfb003438c465f801a4b6230ac00d226d1726006928c8b53003440545a3801a46c22bcc00d234515ae006865e8ab7003436b4117801a045a29fc00d0af10086006802089d3452c2b383ea884b455c002875c884714e434386e0884310847b3842321a1108621084251ec110ae01e83a8872f009c7018d8d044e38fa1c9c06703f2485a12ed35f0f2107ce89d82dd0c1105f622a84bb0901058607c816082d70c64185829680ab05f402a40c1801a166c0d7405b8012471200fc44b0181006e065819a802b1ef43d7400d801a00540c7818709d2006a00ac05b002a006c2ad85490a8a007a02dc00d03e612f4006805b0ab6006c0cd879f02d6201c21541f3801a016c12e84c103e5097602d855b03e7006c0cd853f0cfa10aa00fc56b03e500362b5800d003e156c2a4854503e7463c0f9401f872e003600f800d0b46156c0ca85490a9a1514087825d0726185437985c88727016c1c986c70f3644246e185a91b8d1e6e02d83931b9237142d4c4210b511b1e2b586c684bb007c006810f00b615ac4bb883b04ba03e4363cdcb1b9a44222d1c05b0b46006a313c0f927c117561bb925889d3005402d84e90855172607c89e6883b14d4370425d80b62644307897080b7066400d801500b6066400d841d0d8e1bc412e818d10e226fc44f937109ee258c3a0918884bb016c0cc801b04ba1b1c20e456386d2158a2bfc36f104d15f6053823680b7066400d805b26da107202dc199003600540cc85c90332006c0c9884900b610dc31385430fb61cdc2be86f110bd15f687e83370de223aa2b8c33721f9158e16d9026883b00542bf441586ce16921cac34326490e461b786e280b7016c0cc801b0de215f202dc5d50332006c00a805b0a2e15fa02dc5d5083a1e6c02d85710ac60e541c884150c020d0c46a479b8f36226220ec5d501b20e541c88417083a10623cdc1990896006a313c5230f3517560cc801b04ba15c42b1860320da17542f3856b103917562f381990036175497086a90de2189a481c22720d9239e1e883dd1dd1238e174866528050fc678c83f11ed9235e28d8663119b044c0b748bf969e4faa45ad06b20aa0f3482f479b8a4227422bac33d0f3510ae2158a070df62642215c6f5085515ae81283970ad610dc81288b50a1615d49e481f2916b15ac45a8441088e269a45ac56b132610f44cb441d8ae2) (ReplayFast.packedGroup 6 0x13960d281a90ca50ffe2b6801322950aae1ff819503320aac07b864c85570aac41b86f910a90ffe0ca8199031e139400e800b021a0ffc42284c10aee14da1ffc1950332063c272801d00160434155869b130e25cc43990230e6a43bc260857707fe25e42d885a506ce263234dc18f0d361be444a469b831e004c00e86f913ba13042bb89ed0266048c7b945778a1215cc2b685650aee14cc22a854f0906113442f46578a1213042a7464d8556243c37c892e89cb0aac00e800b021a15b400984e5105e20dc410885506b213fc326898b0dde212c42d84bf0b621a1c09889da89cb1394487886922fe1cd4877865712164624297891c8caf0aac49785b10dde24d2272c2ab06664c3439b879109ca19344e18987112a0d641bf44e58aca15dc15584610ce6004c00e84e502623dd432b8121135e21ca32bc2ab12761be44ac44e58a024c3439c87bd258616c42728979097e3ef2272c2d91f420b94245c9d1118d0aae12184c1097e0aac24580130ada44cc2b2800b075a0074089865700f206542a684e50589195e24580130ada44cc2b2800b075a15dc00e845f0226143436081a3032a15142a68199031e04cc27282c501b2034c016805109e20f7c29b814f0a02195c492890f10d2114c8bf852b02461cd46d887888caf1404199930d111a1ce416c827d0f7a4b0c4bc4537905e212c41b84851041139607c80fb105d122e48a899901f606640c7896510f2121616c8386858b0b142428faf07b23e92242c3cf07a63e9a162ceb11d5e0f2c75942ab8486130425f82ab031e220a155c9d3124614ac0918195033221144b980f71321090e0ca8242848b054429782c48487090c005801d021a122c242853709ca06644b9848501ee0b64122848505563e6a122c5d904890aae0d281a30556037c355820711751396286801309ca1b042b980190332195c299854f0556113432483eb21ee11b232bc0fd02e2004c00e81331ee6048c0908979129e0b647cd82e5117914de00e800b021a121424582430a6e2112242c50d090914de0cc883705b214342b685650016004c23080fb1f3614dc2a782ab089a037c35583af107a452c9e68eb48a6f147429989710246212a245c48b031e2082245c01d00160434121818f09160ccc28680f70a6e220c242c663090a0aac81045378a1a004c27286c10ae6006428090fd0e721ef429b85330a9e11341f5887b10f213c41cd845108d514de009801d111204cc7cd8f73024a21b417288608917063c16c819910e50ffe9dd893a848b1bcc4f14243848a090c0ca82d1034a06a4232868f058e3a041ff886888cb0b444858183068627c21ffc24504860654168830706a6119439a90ef0a6e06942d8848b126a046432b42438486248c12282d1034a004c00e8925031e21a41ff89e1032e0d4c09989f112c64a5448543ff905e090c491824505a221a41ff84650e6a43bc455890b0b62105449a4465905e090c491824505a21b040d381a908ca0c948bf890f06d214de0c1890a88cb143400984e487ff0c1c1938343121e0d641ff87430e6e43f21ffc52b034a06a445581771c2e242a121c00b003a4b240868242858b0f848c242458a1a002c00e83ff0a9e137c12289230cc64b248d94245831e21a4162892507fe176449a8367048a258c33c890b05ca229a1ffc18f10d20b1449281230a560074009813302a21434360800b0aee10dc15585470cc6248c089845f08a637bc7b98ded01f213c441783df069e4a7c0b785e707fe023c95b8916858b1434005801d0a66153c15582c50cc6044a162c1950a1a0a9449185330a9e0aac41780f91f361aac0d281a301be081c45342ab8a1a15cc2b286d12502113430142a58cc64762122c9250a1a004c00e854f0a6e21a409981231fc5090e28692a10cc613042438485168640820c1c2c513d6090c122890f0306445c36186c10d3624d20c1c465048627ac122890f105e0a9400e800b021a0dec49a86bf06ee23b41aa832d029e06940bf818313ea248c07c917f1f023dac7a2873505564d224fac8070d371bbc497446593d6090c4178245054a0074005810d002604c443481211ed603e40cd892309823f8a122c9eb048620bc152801d0016043416281a7002606a4122832506da0dbc0988869126a04847b580f91246201c375892e848b0914360892f0d8627d449a424580260074098886902423782121c2a5058a090c122883708ca445c36186c110b621543768199109d1196009801d06da04c441081211f95091612182a5003a0b140d380130352091419286f310b60dec1bc8131104220ac0908ddf0f8d091636186c110b61bbc42a4243834e0b140d4801d001627ac08682a501ee36fc19281a51f020ccc0a7826100260914232824302623dac0908125055e226c4fd888884870d4c0d28f811b7a0ddc1bd818312123d14121870522c11196232836d06f62632232c013003a04c47b5812111360dbc439424581ee007400589eb021a0a940d382c5035236fc19283531b7a0ccc0a782610ada15dc36d86f3048a119495790230dda1cd439c90ef0f061ddc73a82870c92281c441888f098243cc34d86b4940f06945118f80848b0a9400e800b13d6043407b8dbd034a3e040d382c5035236fc19286f306a60ccc0a78261100e281c32486d509e614343ea873521de204c3be87831cea))) (q (q (ReplayFast.packedGroup 6 0x60e0aa8182860b213c37a885a848f14cc25d854e832f091c8174167803201b417582e505560cd4468890f12762604198826102ce21cc0c38837029e4b6c388839711e608441ae83050d7e065c4c64397834a069c1bb880e82cf26040b8819b0e3e059a1c1c3290656232a19ac06d00320bac155833503361c7c37e83418df227da19ac01905d60aac0cb86fd05eb1bcc4fe4197834a004c00e81a3058249141de86a501a6081a0c1c6c306f6445a0a6c51b0f3902d64e580778df2280a00cd339275e02d406c80d301be15cc2b281a5034e00648168f2b208e3d6404387fd209a01dc30086030a2e1b54183825317b501de31b904a80334ce49d780b501a6037c03685730aca0694005801d0352068c00c86010c061c7c28b86d524ba0c1c121810d269a1a24347802d1f2615da00cd339275e02d406f80d900da06940058013003a068c00c80770d4605340c1824310920a7423f810f242a12f420c864d0f4a0e0c0cb8fd70b764214248894e848727c42794183a6721a8c0d2800b003a06a40d1934d05960c1c1b993df06ea193436982ab23be066c08987e50aee0e0c7c99012829b06940d481a311a2060c16c934d27be232a03bd339275e02d406980df01b201b435a807711a2060c34486f311d101de99c93af0aca002c03b87d7075a144420d84e120e64a840a684e505ae17ac4c3414d83464ebc2b9856d034e48148ef858d0c3e00b4113891280ef4ebc0d481a3083241cc03b838308fe090c38f814d03363a14740802d04fa15da0a6c34108c902d606f80d900da15cc2b281a5001606a4354869d05ea05344f586650cd60c1c30083ad058e106482480b50307234416b88ce829b004c028806d034a06a4155819b248a05343608183060e1b3c163833520920d064f88340866b068c46584652551060e2b9856d267e187c00e800b021a069c0d481a3064a0dcc0c1890b11e2257c3088334829b15cc03685650c020d440a6801300a2069c0d481a325520e5c4f8832506e613ce485834185b224ea17ac0df01b201b42b98565034a004c00e81a9034606540c382f5060e0d3c1a382c70c0204c40cb890b119e24ec16c92a885eb0d041c082f502990e06005801d11ad0bd603685730aca180417a8383209622ec4e182d90dee26021a0c5730aca199430082f5016a05320b3c6f7130d02d61c1907280db02d4174816700da0c1c1b484f2832f065c1a0893f1f950d0615789512059065e82889511fb5059e03680b506d20dbc4af8275060e0ba44f389590dda254c0cb89ea816b059c036836d068202d4434836910c20074009813106da0da443682d5034a0e0481693391f96413c157869d20a10d061a0806d06de0da44af8307070213ce0c98182868301b41a0836906d623c4476836d00260074098812106d20dac47882d507023f2a1a0c3410e6e1afc0a8806d06d20d4c279862711ca4e24497462785561cdc9b681930c4e24a4427930d13ad189e39b86bf02a201b41a988290c4e4e24491462789ea2154313882e89e72564485936d129a4c340c98832868301b41b48743230e212c4a44335a02a3e4413d904c816b01b41b5836906de0db41a980b502ce2394501892f112a256442a890482cf059c036836b06d20dbc1a986bd0682054429284f3126a23a44af8909066a084413087050e864622279c6ed02cd0d060b3806d06de0db4376889a82cf0aac036836b06d20dbc1b6835311be27f4447895311fe215449441158a0e1f5205ac6490e3e002c00c806d060e1b5428b80b509e600749b6811506d60da41b7836d06a620a41a0893512be226c48489bb10b6278c198826102a208440b3809301fa1cd46bf8782868300740058115104221a44858917105e024c1a093f290431afc198882b10f6220c43688671042059c1308211232520ae19886bf02a220ac42288fd129a26a410893129057054419886bf034620ac4788945106608440b3809301fa1cd492d8f1a9057215441588f701fa024c78e485584c2054435f935f10971d0c73a482980da0da41b7836d11d2232c43288cf11b620a439ed30d06831cd48778e7480db01b439e82ed06820aac36086c3118e20f646486ed11811cf6036830f07090d06036830f0c85053639e88e480db002c0d3801303520064036834313c20c9401180510bce45e405a406d80da0d040a688e5067a0aac39ec6f711bd0536036814d06810e0e2f585ed13690d060d3801303524b9c192414d86820cf41c182ab0bd60532272c5eb12b10536497888910a901de79b8227202d01b6272800b034e004c0d48325070a0144036808f029a054c0aa800b00260bb417182e910c2209446388a100ee22b445383370d7a11ec10883630e790e0e0118383222d203e065825287070d0419e83270706212c32482ab1176203c41e8854901f222428386cd101e1c443ea484b909615cc2b282ab0c0221e445dc92f0dee24a2444c9f7133a063422584b3112921e6005801d0346043407b885f9f3a3f0413e8f7e909721540cc883d8dee213a272c1a5034620f44638341104a141c19e88a7070606340cc886111821f54292873521de462427288ac907b0e0c101469b834e06a419f93d327920c92329c36d0686445a326c1a5002600740d4813323fe04da2bbc90f0de624d2272c1a5002600740d48369138e139229bc6792215) (ReplayFast.packedGroup 6 0x21022d7c44d0b5d213e25f84c110d2213a437c44d032a1bcc0c7889d10ba20f442a89e5048e27ca434c85513aa20f44344579a23a17842bc45af903e16bc43e486d878245342ae8005075521ae1d5817c90d32154426467d8cfa48aa427c84f1045219e298878890c34074235481f832a207a42ac52b0f3645f49f5483f885a451c8c4481f903e0fb42d7481f831e207c0ca8822903f21540c786f9112e17c42d8886b10de0d5443245af8df21bcc2d789b7108226f428685f10b6224644a382d304c20ffc4d6825b060e201c36a9377135516be37983590b5e281442e85f110ca24da2d7c3590a6a207c2d7899f088e16c44ad89cd07160e34297842f120e0de4958825b0c1627bc2169147115516be282835910c220fc43385f1071e23bc1bc85b104b6490448689270cea04842d7486786b22196282882c907f0d64217882d0be2247a416c32d05b244443ea442f817210ba40fc359107e111c2d888350a6a0e2c1c68843024214bc217817701721d1c416870f103e4ac2430c447087a265242dc37905e921560c786f31139213e41e88849097049432948498c9211b2422c50d0a9d20f61c4838f106f140407c82a322fd20ce33e87c5092920be0c7887490570d3c17a442f87160e34297842f02f120960a8838f071a134c3a5817690430e3c1c58129092a1f2c3a588aa8f3f1f2c3a584148f370e3c1c5812309291d3e1a486651c6d1c660b4936902251c462df801c8d8f099c3a746978faa3a4c4df467d871a0e3c3c3465f86e24ad232dc5f30039192e28686ad0d4e1b5418392408c3f01bc8b4461588124eaa2fec37105c24ad2279c36f0686145c27945dd8bba347437b8d1e8bbb1bc43758d1a8b93063c58e45a98196095a2bec57d01ee03ec543457d94a603e4631456b9cd606c22adc5970bba0072005c00b0cb5154e005882083cb002c0f2453f80161c42279c00b0af9139600585fc881b002c30f4397801626ca1c0c00b12350d06005892c866b002c4be42f5801625a2006c00b00190aae005864a8487002c3cf41a980161e6a0d3c00b0e31069600586968347002c206419180161b1a0c1c00b0cf90576005865e824f002c30a41178016172203bc00b0b5101b6005856a80bb002c2ad40218016045a00ec00b0a7d00660058020802701748f3400b80da002c00c81a7034600740098237069a0d02009c01d00ee01b4067801305e901de0058019034e068c2b2406d87020aac0058019068a057200ec00b034a068c41782ed024d002e03688b100ee002c00e8191118e063c0c38397104a060c1a48e85114e0bbc121810d01ee3e0a0c8c06d116201dc36486fb10562302036c07700da0cd419f88c70306064441e407780ee1b040d488b109e60dbc0cc88c90de223020d4c1a909ca1bf446041a990c20d641be8077034e068c4f0856511420cac0ca839706f20dd44518e2b0aa60dfc3c790ef230e22e203bc8c7035222c403b86fb032a230203bc1a91162231c03b86fb118106a646381a7034601b419f82390bce008c0d48199107920be0d381a3240e01b2272c38100ed004e009801d1066066a1ffc32909c90bd61ff82f513010e5e1cb88c0868320bc1a0483385820ef2417c6f70dfa261a415c18b00ed20a61bb85728cb7196c28a861523b120861a1879a901706fc405403b841600ec102480f807a3df23cec68304de0b22333c0350ccd1e361a793da8f1716442c786d085230a4480d47718012001409b471182ae1724962470595821be455c41e586e2085c12981e50d820d3438285c902ae4b7a382c34d0d820dc410b92c522d6261236bcf9b027a3b8a362c9031e5d0a16194828489db1b1446a4231804e08c20b0c50102c110161eb84ec857f0c4415f42478a12091a152c513054905f6284817c86430c4c190408b880a022a367c0271c0509e619882788443055c110469b86621e2a142c35505091a561a593788d230b54982465386521e32159c339056519361a68e1a8c4f0b8c876432186421b5a30fc5390d221b922fec53906860dbc2be45bb84de191a2bec695230115de1a685fd24c906a60d381a90d860dbc19245738d824d422b6c379064915961a5857c82bb15cc2b281a7034608dc0ae93d289e71a6c03644e586b24d4c455448b85a609849b5446585a61c2a1ffc6fd0de226321cbc6f511910e0e22f9252870317c4155433582aa1b0432940b581ee266a03bc077097e02d403b82ab13d60c1c37c825b0de6280a05ac33500ee02d415582df05d62744009801d101a04c41ff84b4816b02d415543518ee2153a19ac07705560bac343848a80ef1be403b42dd8d4e1a7c14e407780ee0aaa0b3c45308d9056616e815880ef01dc4f68013003a16c409b895905ae04947e580b585d6231a03bc6f300ed00660d281a30032059c05a8187032a0bac17286ab0d5a081c06c833506a21bf400e8013026201b449d887302423f4a1a8c06d06830d044c04335869e0e02182c525231102d605a81670c920064168806d05d60b943318305106e243c49d936f12e50c16036816700320bac35082ab033649140d281a30d56081c03c82d107060cd44468304866b00640b382eb055602d433186fd13ad02d600c82eb00da00640b38649066a0d44155819b030602d219ac2d111a220dc4c382eb05ca0cdc283890f12761f5407b82612605)) (q (ReplayFast.packedGroup 6 0x27a429581a513b206cc4fc800108ca25543a7892b13924c3439a90ef0ec605da232c3f90f1a27a422b88910a56208222bc3f908ca26c41fc89c90dce182c922843d08ad11961fc81b313f23a144aa86e7248a06944ec80010a2e4c8492e81a31256176c33689ae88af0fe43c689e9139219d433e4397837647b20d2c3f9036627e49b68983100e0d3447083070cc60c24398851324ba24ac950878d13d200041cb889106b20ffc4aa8689238627243a88901034a069c4d892e305a21c2a1cbc3f9036627e49b68983100e0d34470851324ba24ac000800d1d0a26c44aa835508c9069628986d50da20c242fb85f3034a0e5c22b81a6886b149c1c7838b071a1ecc3e1849502320ef424980b70cea250421a478d8d0e14e41fc86e5060e0de4480878d07f2491444881b313f21b5428b89b107f2272421e88728f1b0fe43c689d900021a1c29c86e506de260c34c8955036627e432489af0cca24aa3c6c3f90d0e14e437283070366201c4fc47138bf21b620d9c3f913921c4c1bd853d0dca450c33a86870c1606cc4f4471387f222444e483f90e26260c1ac80010a0e1af40a7838f071a14bc3c388250e861d8e8c3890106f204641fc825b13d204a44aa868910c6230a389c0010a0e1b2435e814f07f20e3c1c5838d09c627a438988910a561e243e687870e6a1c3c3a189c908f622ac8c3808f12aa2404902868905c6470c09c83c509c2182c470842d0ec210dc4d88417236a106a126c61306c60932389c3f909c627a437392450c1619d44e481b38002141c35e814f071e0e2c1c685270f9a06cc38781191b7210d20d9c0010a0e1af40a7838f07160e340d946fb831a224237ac151071e0e3435f88668cf71c4c24545598696029c0b7455584360864929446988464a7c2e1839d869e108c0d485db06690c0e1c7838d113a25840a88f29231107561bd825b1389031e1c4838f09ea11aa000c0010de2000406383028313078400e40c787f2064c3798982815f182c2d7896e80030c0c0c483f9000202bc06380e30dee27a4271898281c727bc2718988818f1be41fc86fd13f102be0c483f913fe0c0c0008a0503261bec4c74001800202bc0c9898e815f0fe437e89fe80030fe406380010dfa27a2000c71f253e0d3c403851b015e0002063c34f100e038c1fc867b03aa13d406389e90ab2260a0eac34f100e19ec38f864907f20e241c784690f721ecc0ea842309c60e7430589830a4216ba0eac71f0c920e3c1c4834f100e19ec23487bb0fb649441fc89e90aaa075233dc9ab13aa25d42acc53909e51556221839d032625ea1cec4e312dd0756457888a81c70d3c28d83f907120e3c1c683ed253e1c7c40385e70c92038c063839d000227a40ea89d4873b0fb406383f907120e3c1c689ff13ca07562348449073a1efa000c6590b2e15641c480010aaa0e2c343842307020ae485890ab207619ec7a5880121121d8c15381d486070fe442883030312213437a84e310b91bd61fc86f110a116be1c5838d088610b2063c3f9018e276427e89b0818f13d427b89aa8187031c06180188a530e241c7838d09ea21820c4c79b0b5e062409181250a52211c41188350dea20e49b688571d0a1bb442e46f58312048c2948823024a20d42d786f51d0a2172294c1870f3616bc0c48193024621d437d8529112d0bf64ef86ed13c906262d7879b05fa064c3cd85af0f1a0bf40c48529869e061c40388848313062437d87ce85fb1e3442382fd06071bf441c42fd90461edc40f885d0a7a0db41c5838f0a3e12543e5878126da3a142db8857106a19d435e852905fa0c0c4df82b510620b44814481fa6da1bb442b47b789f21eda3c6c38b071e147c24a87cb0e96054442a817705fe207c27c878d108e20e43dbd36d10ad1e363c6819312e91e360c992c9131116be1fc885107f216bc0c388908b5f0fe442a85ae873f0d3c28d8899029a011c1cf83af0b321e323cdc7b707f21e6c448818710a11ede37887b6905f00f494146c785be1b1a3e7c18710e91ede3cd87b710ba0fe442884f50a3e1e6c4118389071e0e2c922867527361f1438687bb0fba11ac2a180fb10621f3c42b83490c8a210421d88428f9f0fe442886fb031a20e23dbc7b70312061c1fc88910df6064c43a4189912e0fe44fc81890dfa26223dbc7b70f9e061c44e47cf89ea147c1c4838f0e3e494432484690f761f6c2a1844310fd1ede1fc89ff24a222423cdc3f9071e0e340a888550a56048c3cd87cb0e1a1d2c0bb82ff0f9e13d442885af8326260a00ac389071e0e3400a43f98b5e0664417883f0b5e06644bd852b07f2263c3cd87cb0e9646242d8893c8cfb0e3c1c5838d0a4e10b496684928a530e3c1c5867c87f3066441f85af12f614a44b3838b071a063c43a836712de183c220842d0f6e1d2c2d2401589fa0fe400a846a907f12fc2d7838b071a0664427898f10de063c43a896f0a5e21cc47a8699256624f4305883e90e70d8c217486f833216bc434c967088225ba427c5af0332259c41e896b088e06642d7883d12d61afc1c4838f071a06540c7883910ea053c28285310f9a1e243d8873507ee0fe43b087d50bce023c46989111c8222ca41ec50b0a6620ce226854e80af408c2838056903f0e3c1c588328b5f207c0ca86f3031e213c2d7883d0e4621bc4de483d903e142428589ab107a) (ReplayFast.packedGroup 6 0x203432a8455097a185c67f8a830a424e942a187db0f5a1cdc3da885d0cd611ec811808f01e2121c1cc927d0bce456c11d461786ca185c36f842d0cea4a4232ad3a5101a14842a187db0e6e1bc442a461da4961d8487e8bc48063061c01886f1101a3382018c80d006213663788c18889f024c30e4031901a00c40dfc6f1150500c640681bf00621c5c3788bcc837f1bc46754031901a188c018415d8de233ca018c80d0c260d344038521029e13dc2a187b50fb21f6c39b87ad00621bc4427403189ee1b2480f866524ba11fc40a84d709b2179c93e87e30062023c34587b307c2148411184f70a761504444842d016e0ec425c812b089e057474890e121c606fc3c4863b201a118c32a424381f23152022c6f119c10106121814c807307340228041029900de01b8038875f00f41d744cd8e5e12b43dd87dd099a150a380d15b0e0208e2444c52124d120e68c48c088bf712d425791c708aa20e2058c27d1701027e10b80b1042e17ec0ed81a7267a027a443c31901de168a310d1ed0c4105ae0da816b221d212610c808c8c4321243104885847a21a42ff4883840e1fbc0f645dd8a82177243fc6f7184921f637b90d68f4715743d1487b82ae454a43cc1b51b36443a393c72727c921d637b8cc690e71bdc3788d4c90df1bc45614869847a166c11b48678f2a0dfa431c26101ee4d5a430ccdf0dda338242ecc5d0dda316a207c3e10172103a42bc6fd0de21bdc67f485599e62a0c3208cfe8eab19943aa92fb231520562fc847e80e711542578073239d0a9625e84550a260d3433182a52306444c40a485189f613d453d484f99e631749868a82909b323c6a6930d156520a66668a75261a313a389c217105115461a686610e25027e2a8809f0031212610d823c8adb1b0c10b856c908f44f481f4843824225c2420c725228520ee26b90028aa3154400c429f853e1a8414b43f991f220ea117c08d045e0fa41fc483fa16a101446290a882bb04b40ae85a3011920e626b845d1199191e16b82d9189915462d18550807300e40a6445b88b6191a41ac01708ba494a418c4f509ee34a2412cb0f0dda2c32411c6f110431bdc5a0481f8022001408940e782a6085c38c80e70ae520063788d468fc3192424547d18be606423e7c2d901ee39523e6c64925011efe877832905b223623dcc34d100d1ede6c581a28f5f068c9fd479b84da00623b1c34f0e3e4c840d486590ec51e366c5834116f61d8e0d3868527f51c1e33f81a689b70d3c71584da8dff03ec0a445f98bf217d400e46f58dfa1bd237dc2e50cca221a37ac6f119f119de2b0923a88df192423745af8a4a19da2b1c5630b5d19f63788aac8cef1484594466d8de22e62001c6430e99000600080028c87000437f45af80021f422b1c0010e0d14a600087e089a71bbc697449382424ffa232c33f266d115e07b80f918f910be1af8121081b03e49ff438f834a33921c6c2d916b10e2e3788be487131bc459d43038dee354217ec52f1a7509be090889e834b14bc09b4183869a0bd2031c2e900c504de30980b9230e451c4d340e39cfa4622063c0eb00e204da057c5c123da11fa02bc539060e0c348a185e10819013e3478562802b144c03686d0800302bc00a804f034a031c17e80e3140a060c35e8001034a13ec44e852500ae0c0c07880f7126e075633586768307063405740e3809e069405786ed03061cfc0d2800125b624c41c7838d25ae1d0c2ba895b031a39d444b40c78002069427d814f071e0e3407186bf0a461e243dc80c681c7013c00a8001140a038c3e0873f0c81013e0578015009e1ce439f87bd03064db407189e4830700040d284fb029e0e3c1c686bf0a46134a027c0af26da00540d2804f0de22792027c0150002069427d8389071a4c34027893708fe49742f38517137a11241fb87af0f7a038e00081a5018f03e4063404f80020694291814f0d7e013a057c01509260694378898e809f03e4294401589260054271825b0cda0d4c1bc886911ea10bc4b74015834a1bdc2498001015e0dbc02780e326da2754232925d08fe0ba43328d8f09aa145c0c1859b135a362c14e844911ba03c40498014809f124c0d286f7015e06940278449088627349b689a51382145c22b925d123d013e057867d03aa00040d284fb071e0e2c02785430cea1f641c885b70f661f0c30584df09aa16bc24a8643139a04644a5826f255a4c8c171868185720b2a057c67d03aa00040d284fb12f621d443488210a8624f43ec91c30f6602ba33ec1d5248a19d40c6897b10d2013e00081a509f60e3c1c5804f273507560ea81a48cdb138c406887483ab147c292852103aa21d4271888a8c872714410887e84df09bc5eb44938dfa0692232c9d5124e115e0d28001261a03f439c87bd018d0fe63458681003906ce07882a4834b0fe40d98983034a1bcc4ff44358bce4a8216dc2db24bd015e000814f071e0e3402b41b387f206944ff81b30dd627e20d9c3f903664db44ec41b380020fe428081a513fe1afc0d98735031a224429883670c8220944fc812126e225520d9c3f9034a27fc37a86fa834b0fe40d989f908ae260c1b783430c860fe42328955034a27643c689e9000224ac986939913921cd421a889088cb0fe40d989f908ae260c1a181a513b200041c7874f1c6e2124495445787f2115c44883590f1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d466342b785ae0ada456c7971591229e37b8bca88af115c52d80fb154112ce27b87d9096643bc50d830514d9228e1a286c30cca11fc6c585f509b9228617b8af8913704841cf42f7829e114c87e816101f20bda44ccaab0faa321a43bc2eb10ed1b1e45b82df0bbe45146cd446b8cca1b1a17bc46b05ee39e21f7c3ef08d521de0da887910ee0a72031c7db0e6e1f540318aee91231bdc65f4821904210b2445c6f71a792086247878889671f6c448882081830b64445401f8dfa007c95e80c109660112445c2d718811ffe37b8cde8967063400f836b0182138c3788b2705361aec9b6937118e634a43978cb0825b222c549412b901a1bb2060c4b3003e0ddc06591cb025a04ac0c388990a824af437680c1112e1bc437e85ed19d61ffc54140c1a26a045c1a6911d018122660c684b28dff0b5437f45238a42148c67541c38b8a472c095812d069a44740e148978de21bf45e648758de221d2314c1d904110afe0ec92bb058e046431482be8967007c95e84b311320e7429288969133226425987db0dfa226a44ec6f11939226e2a086ed253e179c38f8649069e201c3dd87ad0de2112444d45ff8696029c88a85ff0f370d2c10b80a710d1041e10b85648203041c0808573818a032400c40e78ae60d3c360837102a6029c88080e7029915ce1b88153042e07942b980ad018a03243cd489b99e6248466a4899896602fa1cec6fd0739225e27b880f8892150a234c469150512ce0c9801f06d61bdc27186bb0966203c3788a20901f1bc4224880e89670dac35d84e30a4a12cc447936d26e21bc45398a610fd22a9a447c6f1156512ce292836b0d76138c27b84b326e21bc4447835f189a112445444b386d61aec27186f1191e11242594895a6e22a9c3f48a7291231f643ed90ef0e6e46243ea87611749213e3ec87db21de1cdc8c487d5189520e63ea87611765208639b87e2888b04841af84448fc71f543b08ac48aeb15d4647443182420d7c1cf40638fb21f6c877873723121f54626404f84220d8c1f086130861007e00f84e3009e018c3788c2680c7013c00f86f108921f8c27b818d00c62b72397c5250fd1160e37886f71875018e292854311521f645fd90ef0aea20e2027c04f003e064c42e404f803e138c02786f1003e21541b18031109e149444f88a9024231cc2ba8cb0809f007c27180630de2007c02784490e5e06342c1472f82b6208440a818d0e5d205692e84d509ae0ba480f866526da0d0c40a86bb0d160c4435987550b7a12e2410c18d101f2bbc47d88a8809f007c410844906c6149444f8543023204843ec90ef230e013c407482180c61bc400f889108920d8c44f8121104122461b19371111f1124292889f115204846264821a6e2064c539444581f225b214dc6f71a69018e14d86f1003e138c69a8193153621541b18525088a32c48c481210e864ffc39b80f700c60cf4639444586d21a3c17193370aea0c244478c7280c74b6c320902318e634a4078806285371bc400f84e305360634410422d8ec2024c116429b803e1bc41b1852509c60a6c448918902421d0c22287370ec2064c547489186c60a6c44884e31131224629284e306d21a3c171933703260c24164811902ee11143a187370ec22a3a14dc36309c60a6c5f58465198e04842228d1e85370d8c29284e31122225c19f889505d21aec0c98311062622648c481210e86111439b8809151e0cec9ff847b01e2023c14d933b0479226665b85250fef10ec3fb4897977e04842228bd4912b0d8c2718193112a04842228a8f0a4a46243a1873706c6048422292db18d122566268a730faa1cd48779187196d2246271836908ca1a3c17193370aea064c1848bb51482223e16480f702324ffa2c4c5250b11222e52a87e914cd22260da88e2888b111444f48638e6a4c3242ec85d276d21862218b1e90bb4db49e14855831a2c9a427c193153520962908523165d203e3788cb68fc7064c52647c78ec2287a2c1c193144100a62c183d50051065e83781971eb507a62e281e883f707ec80641c3822e17e411e823b0436168c0e1801c8f6b2b443b08a208e5f1c5c568471b804a1c6a393c33310c51bb642b917a8d93085c2c6465583ea203a0acc37102b1189616987c68c3b13044bb40318896342200fc01f006113360468018881f111421d8cca873f03dc9ff414b8886112466b40318dfa052c0188c0d15aa13dc26c869917fa0d7c137414b8dfa00c40a5839f259620949d285430fb243bc8c38ceb0dda33a21cfc14b274a00c489f85250fee096c1a9839e8297052c20786f119c233ac27b85250fed11a63b08bcc881f052c1b1869904b60c1c40393cb081e09bc649440f8d0e14e41b1840f073f1a6444f81211929052e018814b073b1bc4587414b80622c0c27b85390d322bc4343842304b60c1c4038b07017e1c7c94f84691c560e7c324839d15c206ec2dc80fb05aa029c26685fb02961ab403c87271601185e29085251609113e27b844e8a771d843ea8ba680631bf40c380310a7633a440686ed19d514ee01893a50e5e195436485210a76203430e8455097a185c3768a830c4a2f3230bc3e1150233fc5e587610e6a204c3d986168c3b14842a187db0e6e215430e86ed15011cbe60b880d0dda306232ac0310caa1b2640688608cab0f8429093a50a76150c3ec88130f66) (ReplayFast.packedGroup 6 0x1f5439c84ad0966018c6494445825a02fa1dac123071104b6234803106de017c00f818d26da217424b84450a3e0e5438e812d08922d8c1da84b315c60d7c2bf896c888b2a5459085250afe111224bc4650f6911165908cab088a3492234c18d00620dbc35d801f00be11a49db8497024a13dc50b835f113e2a4421f8a8489ef12cc571835f113e31ac21f8c5e89670b541c4449780be125c37b8cae892f007c02f803108d24edc24b86f71531125e24b86890a3e1f54454873510c243bc3d087df016e21fc9c286f71711125e37b8c7087130e243ea44698dee34b2096c12d142d1126092812315e90ede1da8a5501f62a4a1dac0f701f231b214dc3b5076e158a018c05f0de200c437e8ce080631bc402f801f1a5e1124658829b00622152227c33305aa1d4a018d36d106204941af8031113d112602f86f126e20a6a118d2f50ce2177c14c82312289103e8f4857085e30bc439a405f8dfa017a1fbc2d710850e2e16c832906fd0bde16c832910cd0a36195835706fd018e16c860680bf017c0c3806280bf0a34031801f0716017c378844909ee103c922867505ee28dc53e8e850bda147c5318543024a1f643ed87dd0f861eb42569107092e29ec26884510f2e144c33183f714a20e6416a90f909110bde22484f70966147c2a187d90fb61cdc3dd853b0ec20bdc3cb8bc4881f13dc967940708d1017e1c5828d00c6007c22486f1069a13dc2078a8314fa3a1440392450a3e298c53d867500bd103e1a684f70f8e0dec207851f0a8622a43ec87db0e6e1eec17b88a3089d103e451840e8f8f13dc96786f50a86201c3ec87db115e33ca2bac14b11510e2e14684f7003e10ec28f85b70aea229c3b087370fb60e2a2dbc6f7150115d6031828d0a821bb49228675003e10ec28f8e8509ee112437b85431502326c3ec87db115204943e1873718b6441c678866b10ee24ca1fdc7350f861fea178c7c3220d0a360c6806385e216dc0c9871f0c920d3c27b801f00c62c24224851f0a8638ac40387db15c215d4583406380c60bc42db8193253e1c7c2cb85e7069e054c36184f7003e14943e386030bbe176c22487e30246150c44f87d90fb60d4c3e187ad0dc60c9433a849709a20fec047814d23860a323f1c34f1c56201c8e18c5719da1cbc64b47c78a4a018c17885b703261c7c324851b09ee007c22487b91c561e343fb854302461f6c44f87bb06c630449b18bec8b6f0bc403184f7003e064c21d913f0a3e048c22486f70a86227c3ec835f0f66326c8e18ce90c160f8421683b319a50e2e0a5854285e3018c2a0838b05e2066a259cbc70fe23392227c7b918a90bc627b801f089e0bc422484b31436147c9b687b50a86286450887d90fba114c09287c3095a125c37f8675141e1fe42db44b3889213dc259851f0a861f643ed87370f761f8c3b082f7115912ce56587f116510bc600f844f09ee054429284b3024611242a1889f0fb21f6c17882ff06be1cdc9b687b50f8e29ac534845307c21e223e3c76121fa2eea2bfc2d10afd12ce00f844f06de11243da86bb0a4a13dc25985428f6b0d0c9028e372386135433091f12559113e1b7857f05a2113c3da8449114613dc28f85430fba12b43ed87bb0e6e1f643dc8465114204940a487c7141e03ec50c47c789ee147c2a187db0f761cdc3ec88a905ee2b9a3daca1b0892228c57485af1151113e2bf82d106de13dc292844f024611242a1889f0fba0bc41af84ad265a119445187b90f6a293c07d8a6a8f6b22a43a98c44889f0dbc27b844911461ee4232844f14da296c3978aa0889f14942a188a90fb2311c87783048717018c1c580be88771bdc67b438b889e181400f838b0a3e13dc21d87f50dee1f1a21dc38b0892048c28f836f09ee150c44f87db06be1cdc37b843b0d7620e221dca3f14e217b434491c3210a2a7c305843a889f007c1c5851f09ee119438e844f0f6a1fd639b87db101d1ed637b8aed25b6287a227c51f09ee048c224889f0a860d8c1af86f714e2213c23a8c0687170dbc290838b0f6a112422747b589ee1bdc5558be301264fca227c52509ee501a1c5c52109ee119435d844f23d20e2a290c6f71671113e292918911210e2e37b889880c7007c29080630a360d3c38f864907161bc40c9880724ba112422745758f764d8a227ccf30fea31721c5c1930de9018e00f852127de018c1c5844909ee1bc42a187db0e6e11a43da8343024615d21c5d3ef0dea0e2c1a18807100219f4224844e80c7007c290844900c50e2607b923c80c74fbc27b838900c60e749b686f114422cd42a187d90fb622be39b87bb05ed018e27b81230a86227c3ec87db05e20d9c1af90ef0e6e22f464e806308ea22ba45ec34d100e119467990fd15050e269f786f508ca150c3ec90ef11760c141c448bb8de23302290c5410dda064c00f830327de1482410c6f10dee350a290c5410a421bb22bac89f06a64cdc35d80628a431bc437b857480c7227c1b3806286071bc4181440f99ca1484207443b82a2147c27b83e10876150c44f87d905fe1ecc41048a19142284245cc12502462bc23fbc61709ee2c2467287f7182522ce33c89628f8f1f1c567440f94fa315c20788a8916303e4641457589ee2d045598d43024610ec2ba40b585aa02d2031c543113e018c1af8a72915f46249e085a48aeb227c454836706be)) (q (ReplayFast.packedGroup 6 0x8c4994851724ba358c1098791261e057e0a78dd905b203dc0af8261260d08c613c8231050e09e428b82310a7a055402086c1101a003492286e7264204442e081a323da0f9436886a108fa1a7c1de80d31f1509e60448d630082397c02c8a97195a308c0a782d701820a34136c7910e6e45fc3cb8d26811308c402c82790a2e49740208e5f0462016413c826d0516145c987821f01120a4c12e408981120a4e1ad8b9c843f032c0ec858d270a16a410f911e8113376407b87910f2612b416c814f02be097c379808926b62e72145c0cb077a0dcc322924506160b0c129426d8462016402082790a2e0a2c136835704ba1e4439b930f052645fc3cb86f31a950a4e145823100b2010413c85171bb20b64136835704ba1e4439b878f0ed608441b98e5f261e053c8bf80f702be097c3798d411a96184c12581cf26424a842f98191269a2e72145ce8504610a1e1a4864484f33a14994422781ee09840af40c1952e31bc0608cad01ee0e2c130822684630104449422782be1e420e9c1d315d50896220843284274cbc1bf86f30f6906b628b85f321d61b441cc846e82bf1dd439b816302be0a0c14384cb044e089413c41a18172184c6aa92a5237d05e629582fc823f29243a88a9c82372d443a88b8a813b0de4990809d03520c2408d81a7132e007208dc6590e6102762b3861b0f5d02561ba86891c6e1e748e186812259010602080a100820d3c02c8bd9030e2b343f280f1229202541fb8bbc812b01040c38acd012a1a645f0409586b21694877878f1c560e2c5d8404180b2084c11881870ff6146c0c3939704ba1e3c8778041139e462498340418a360d3c0c3939704ba1e443c790ef0fca02a44e7817902ee02dc08c811f02360a7c136809d01e2056c94f871f0bce192404a8dd904ce01041499292812b0b643ba832b06fa0a2c94d81a1035a021c321872101290a7e3a886f31a8109b63798c3884bb0e2c379925d191908c610980592651084e195834f030e084c6bd82310fca03c412e8afb05ae0dfc3c887751c561c7c3f08aea829336640a4425d869e08c43f280f1030e084c6bd832b0ec638ac38f81d30c920df41308c050ea232ca118c187042635ec1958059164632b416b837f0f1e43bc8c4852f1a41084e0b982310d320d3c3f280f106ea061c19587631c56201c3448e3715b24a7c8e1932115d6207c324865906ae06bc1094231869e05cc3f280f106ea061c19583590ec638ac40386890d3238dc94f91c303a6207c32486590572084e8db837d04be0b3a0e9cbf70ea231da0b9d2972385022608c806280b301640448a3d0a0a028451e8e5f11263a144069245177a2f8433a835505ae049434b8bb10f2e1d4c5ef408980b20224050c6f317d102261a783ed1c56061c403871f252e2ec45668bdf0c92108c07d835909fa262c5f040598142022402c86f3265e2ac43e38cc480b3061c28d80a10112497411882410de64cbc1958b3f198a3234323815102420e2c13086530f1e43bc3be918902e60ac4267852f0b6a01643c181d30426482a118c6f3265e2cfc6628c8d187205441c5825d045b1e3c115c4cf27450226115837302aa022405083ed0d8209b4065822d0692099c45b866505be1b1c11886d90eaa13540c2422d8bda0cac3798ab1191a141411682fb105909b63798ab10e2e30e2115c089014209b41a482670cca0b7c14c81ab04564c3a136d3970de62ac44328c8c8113061c05093970a360fb494f871f252e49740dd86490b2e196419a85df01120a7c3fd4089869e054c19586c106e21b8412f826d011205340788dd906fb0b64886838a853f37641c5878f21de1bcc7138c3881430cac3ff80a106fa20341bd92450dce19d42f6832b0d821f8c23f83490cca176c26e859b053e181c11682fb0e160b5c659429f8cea2aa4537812506aa0b5c1bf878f0f261df425682b50292097c078829e8fc717b419587e30a0a08b417d870b105a440a3f1ca5d1552212c53747c785ae1c2a1bec32b06fa1ffc050819a8cf71f1c3f1466f8cde29ba050c3ed1c560d3c0c3871f252e201c6bd86490846028459b8afb15d62cc427e80fb0cf64d8a050c0a121de1e3c1bf838b220502862d280a08fff0fb4742874f0d32470c94b87ff0fba28723ffc3590f7e1414303882d18ed1efe1ac8a5d0f7e2aa23fdc6f3167d028665e8da31a75022605080888f7f1efc2d24039869e146c951803886330c6413589a08f7743bc98b43ef8a0a053c3dd83ef0f0d06ce98693e7036633ba3fcc60719cd1fde60a87f5834a339a3f8d1471aa91f8e5248a3d009e2a7225ac4b510760e04896478d86f21e3426a92b10dca18643db47dd959a181c595464f97ba34ec3278cb28f8f1f1c38b860718551f1e5ee81a517451ed69888c8c8cdf2ef438b8c048c9f4e2c3b042f586920bd221cc52707c210e4440404f887a14bc02745638ac60f0229bc2610a6d09761ab82d304c2097414646078a0a17b4049876124aa05b2057c6e7248a0554337864f015d15fe28293d48aeb0b9415f45638b861fb412b80c9229914ee343841c88d3017c27b8445832604b6018805f003e04b428985630a7613dc222837b248a19d437e84fb192604942348c510f2e228c66c8bc30ff64bbc2b845638dfa29da29dd2050a3a13dc3a786fd0aea3142289c6fd19b513de37e87fe88d3) (ReplayFast.packedGroup 6 0x4bc09b86f3012904de1a686c106f614f492287b70bea086c13980cf047904be50e886516450286050811f8652013c6b18041030e029c0a680f10e3e192408f8afb04c20df208fc11f180a30ac245852f27461dca08fc2d90652046c130848b02421dcc1159300823732b40d28cb2814305c40cd404f809e028408d8c1518b23374585818714fe141407b814f0c220d9435f93e70e6a204c3d98ce70a5a0f8421e89a7085a1b7c3c480b7091e04bc67a40a18142046e379804f809e046c67e8e851615046e020834d012a201c74286991c6e2cc45918aeb15b22cdc32484fd06ae4d8c17b87c0812b34cc6468c39167e0d5c0c3811a809f01041a6804f19fa305462c8cdd100e1a6471b836319de33d40bc8ce70c9213f409180b926c608cc0bd404f80820d341ac811f100e1a6402793eb0e8643bc39b878f012a1efc19690fd071631fa04ac6890272010405380950299047e61c8d41034a34ca04ac0f1069a201c34c9205103e013c0c0809505a20e1a08dc865156101860d28c76809f34ec0bc8c31026e34aa020c041009e01840c68bc880c3013c0c680610ebe047a030c04f031a013c0208c5900c2032c1bb811b19ba145c04e818719fa29fc0a38c9905aa0984673860f103233d48e581190292113c67741498cc612f422a8480828f010402780610236337404e821f16e901860208c590662013c60a821100c2337428b818714fe053c0a38c9905aa09841ae82270ef2205c3938649029233f435f86110d361e0c67a8735036615c42628cef0dbe12f422a867509024dd20a4c517248a4c8436885f30345051e020814705ca2dd20a3c041009e3a1467e8c1502be188c7428cfd030e0d9435f8c5914fe03dc0a78211066241347c881110cc6421c13b827d086a1d9208fc04f0082337408dc1870235018638b818714fd013e020804f023e2f245668be9068601849b682e91c562f7c51e8147177a39d43a1873702c244e40208bc9028e2ef4090847f24ba145c0dd8bd91c5628f49b68bdf01f219941748be90a621afc1a18ba3237618445a3839511c60c44904875507de3fac2318ffe828f0ba41b48267039101860208bc9028e0dac0304147976201045e48ba326da2f7c5ee91870e86064c39b930d1479047e0a3814906d6047c1ca8abe8293047c56c81491c56497450e85170e2e2c8a0a4c04f023e2cfc56c8611028e2bac9b68b3101f6188c0c981111f21047e0a3811f08ea047c027823126c2051c9b682e91c5611fc92e8517037646ec0a4853104da39d43a187470e921cdc3b6881b04ba292410886110dbe092c153904c829330e455887171a65047e11881470686013c08f836b02924db41ca8193070a0b440b985170daa19240e98c4914ba31fc2078e7483a728ac5b4936f172105261a18cc5191a0b5413081490a2e064c558936d1a964ddc36a41499a660524176819304262ac20a4c36b104d047e0a3804f0292064c9b6811103a6188c0af811f01ee3e42136c66f195907261a18395039109762b887611a4d0526027814884634dc40a34173970e084c515415f8c224cca0a4cc390ea235020a3c7eb0082013c67e8b0b06ce3164198814719320b5473a87430292089c53f41499cea1d0c3ba826105aa0d3c38f88070c924d9a0a3c041009e33f458581470336010401c8ce70ea230545ba868f03b20b949c280d30405051e585819b19ea10543a284ad024631642988367069e00e46738751182a201c67780fb12da051c5ba82d100f24b02027c041009e2f241b78061872a2d1a027c06106de1aec0274061809e01040308c150292027466e4149808238ac08dc7f914fd01860208b0b0ea2339a027c041009e145c0308bc9159a2ec40c984f3264628f428e864902362ef4118918882370d0c98e8b4680c3013c020806102e6145c0af819309ca4c8c324811b143a2bec07b82d50e4e1ccc0a4411b86de027408d42318e861dd4393411b872a046a0afc15f161505ce04e81d280c3013c0b9806106864c7455f8343263a027408d4173809e01040b982310326027408f4231808205cc027815f99ce1d4404e8c14809f01040278bc917b22b345d88193147a452428287d50e6a43bc8c484971779013e020804f04ba08c40af836f04da09e414382d519590a1e19b82791a4232b4297835f2312089c3a142798a0a181c3278cb30a720d7c09092b90d2d09b63ee8b2284bb31bc3038c768463010424b815e8427181c5c5415f8ff23372027c04102e6084c0af804f14fe2a5c537836f0cf62a7429780e30cea0e44372861909aa4ab49c79322809f01040b9815f0426064c66e8c99252e339c027852f182a038c33a93fa84274e5462c41739616064c50e415f808205cc24b8a7e8183131c24a40a18fee3372044c5d1003901661aa832b06fe089c3c8404181120284044804100b202745ec404181120284044815f177a2e8c1ab8041147a01645ec8e5f01820b5c1bf87910e6e45fc0068bde818302240af8bbd1746010402c8bd91cbe2b343af8bb106ae0b4c060837e82bf02240508ba302be1d3c5d8415f86ae0e2c3c790ef262e3a1456640c18f761e3a044c0411cbe016404480c126521d7c28b932f261e09740af87908183084c044804100b202740604227829e089a060ce5f152e32b40a7835505ae0304136837e842702240208e5f00b2))) (q (q (ReplayFast.packedGroup 6 0xd1410b80ab0136095411e886904da006205fc11f08d2047c0618275042a02fc0ac821d10ae042495e86f70dfa10ec678817319d108760c980be82b3064c11940bf84ea08540618475017d031634481588137087406283e701360232136c0c90631084e55588ab14e104de28f85ae82174f3c384826c81970d7c10940c384ea08540c680cb026e1e5c33583770a8204ac071885708d2042c3738d8f034e1e5c42b9245006a030c2a080e3025609dc17581bd0636229213bc797127104de09b8275042a061c3af818d01960ddc2a080e302c604ac1de86e71b1e069c3b8918b037a24ca139c5e902d9042e28883a502161dc4974848884df0f4c86642318d520a72052c0df01b24a1405280df046109b67618f490e363c8a133c071040d097637b8a2c84ab085c1a28798846300f420b4215842a040c0c2871d023e208c0c9822b104213ec11885dc82cb05947614215828e06140818215017e08cc23481090dfa048c1b193c5113e110c0bd42338dfa44fa10ac1030a821faa0a3c147042a08cc12a871d060509560c9824b885204b2119c103030a0854119811f0dee2f8c3a8888a846708cc02f8b2084671d7c290422b8dee223a10ac14704560852118c525230e10fc3a0422b830a007c0c984e30a4a08ac3cb8821230e43bc2ee87d9087e150c27c84fb111d08ae292875f10424ecc8c390ef0fb2089e2218542843f2a7c3a88a3e842b051c081801f0ebe138c411421389ea09ba0a3c18502061bf40a3843b16121d7c1c78512828f007c37b86fd02c61b0c3af86870a721a6412d8423227e326c18a8353028e4f14137844319d1074e221844b162507262218b04838702ac0704185830a070c37b8bf8838706140e1810315a64db45f986f117f6138c5fa8bf102e7114c09184f50a4a05442218543113e1f643ed82ff21de1f0c3c381730fbd070e0c286fd17d906160c2811f0e3a160a0c2c6fd030a1d7c0d9c6f7182d061602f8c0c820706340c281030dfa06cc37b8c5b030e20347428645001a294462b8c3d248a0c9c62a81250cea0fec87e41b380be31420c2c18d02061bf40afc6f118b9052637b8a5e825f1bc4530403b840a00ec9c14103825e1bf40c3812d02be3a140c68149030e04b429e81550a8204ac2db843b0dce491427d924b0a3e19d439281030a22178422886f719d2326c2218125030a150a081c51f0b6e1bdc64d8cf1024a0bc487e40c3877a040c06141858e2a1f620c0c6f7193505ee37b8ce882e7109c475416390ae145c0b1412f825e063442b4163a4ba215a0afc0ab068a491437385c10c4105261a486650da61b9c3228396828f457c25e80732462480a09bc187025904be3af8030823f199492e871f0a2e04b208ecf8f04f609fc80992bf2105046e971912081d30d6445f40e783b20dc417286890d264e1495d865f269a069c06280c901d6174c01d801881c73a1437640c786c649ba057c32104a902868f6855d2241025633b845e80fb0c247bb407ba7ea3bfa027c047075501069078da10ce5000e02084290005006e07291a48007006c0c680410036000c03e80af16ea1bcc5ce401b8082006c0c9804f00061e5c44488150e3a1aec1a98b69157e2e745c888b31729006e02080030036085c0cd80a70a361c7c88786948037013c001804100fa19943dc871f00364c7c738936126122dd4987832d06fe1e3c3c890ef0e6e39d48bf8d4a8037199438f87b91ce2228c03d801b06a62afc090809501f21d4c4b6832d1d1d02566178d27034a34da03ec0030082199417586510f4e21e413480a701460c8a027c0030082013c36081e52202032429f404f8006099c020834d0df6199416f846b25f623e43dc847f0e3e1d5408785f50022064435992ed0595000e001804f06d60e545ad804f000601040c683c505a20dac1ca937126da085c0c98b6914562afc130931510c62e42027c003032606349b68111009e4dc403d936d154601f431180950142292456c873d185d028616a80a10c223e7c1768abe814314c407186dd1f21025661c8d33167e06946a0407da6da2a8c9b884e3026a36647b4407b980a046c57d4061800a0432027cc6f00c22fda00dca97149228740d28a9c8007010400182170036316466e804f14fe14143c68cfd00f6079464c82d504c201f42ea83770c16094c40c81c319e901f653f8b0b268a39d203dca7f016e032c585934523d5013e0208217030e029c0a680e70aca2c2c0788c9903560b54130878d19fa39d43a1871f0eea1924144401b809e0104001878d0036085c0cd81550baa032c1bb871304a617140e180c7030a13541a0401b8082006c0f2404f80060104073804f05ae0b64624404f80821e34073804f1bb201043c6834d014e44542fa82170aca06ac0a680f10a36061c0a986c106520984141877321de1ee438f8757002e03a41f584f10a3a46243fd404f8f1a4c1a001c095009e326466e8c15023e30540508cfd18b20b541308611103233d435f8a7f0a0a03dc199814f06ba010493d81630e6a1ce43c18777042a1c9c2c5897f0446334400182a519dd000e19982d5111a113c03e807b023a000c8ca40a1808204dc050411f830e02863fa8b0a812b013c04a8c6f18920b5c5fb8d630082028452e832d06fe1e4439b90fd0f7231fa050c18700c301845754095823e013c6b180410142) (ReplayFast.packedGroup 6 0x1cdc50084bd00e64b6c89d87e503a104762a086ed001a038c95e81b3025608cc211860b09ee16240bd40e38dfa10ea02fc05f19b503065fe872f182100de64a872f19c50036060800d006e1234071836b0d760634378811d025e058c577834326da4dc40968123070a044464181350a2e03e47a58f72823b0034071818d06d6030401b851f023a4db411588a90896177208ec6f10d76147c08584fb023a0d0c9b8838505a207241da8afe823b0ccc27d86f10dee147c41188730392213445493fd076a059c663873b0c6e0bec13e84650ed208a45f5410b8456225451040e381821bf4071810382be00c2071c03701821bf43788a830a3e0562060c0c1001a0de401b86f701c6063435d810326da297c5768c79024613ec221889f06be312c073828a8207038c00683790d760634060803702061bdc5768c8102e631e2071c6fd0182003401b8103017e0b3a060c00d006e040c01b80c101c6063413a848d02160b8c8e1868908ca1f9c08d811900b6182413a84fb0a3e22a41c486370239042e06086f70a3e07241258cb481c70304006803702061bf428f824b02f5030600680370dee042c081818d153e287c0718123091a29c4109835f0e8a1c340608a8c82170744081c09d0259038e073825c801b038c10a800d006e05241a1936d035e0614081812f0de2320c577812d01f20d8c28b938d021506be006814926e200340a4936d01c61bc41a18037043e04b40e48517035e32ea10fd36d14e62a9c3978a2106da0e5451741afa71a059a0a4c0e3042a05240b1c6f70de2323a0a4c03701c608ac27d8583001a1e840c6882281c7038c00680371d0a119417191c3240a1a2426a84e102c64dc40c282150a3e05240d7811b09f604b4091836302ee227c3a18437050e1cdc2f7841a82c7038c006937101c6003474280370a3e058c27d86f71152110c16f87a11659058e74284650dee292c10f8a1e81c7085401b80e3030a040c0b18adf149e0d8c09184fb113e110c621416381c6040c006836f042a00dc17b936d072a0bf4096842902c60a1c19b82ff060a1d0c39b90fd16ad0bfe2218ae485fb283c52c817314ad0bde071818506ba040c10a8037029213ec09281af113e1bdc2258c6685171bdc5ae41af8dee2bb2071c00d06de00dc07181af05161bdc603839516950a2e145936d039228343978a4685171bdc0e48a4a835f038c006836f006e147c0d7936d072a0a2c51284fb0f4222a42218af685170724504872f145106be24680e3026a003401b828b268206bc37b81c9143e048c16a9392851706bc37b8a2d039313ec0a541af8dee29c40d78afc81c70634006c0370a3e038c10a86fd0de200340e48c5d02b3056445441c9806e038c37e86f1001a085414581c90a3e0614607824b888622a20e4c24b03922b8417b8c52839313ec28f88a90f420722145c03701c61bf4378800d04db491434286e70dfa0854096826d23da145c088815b0da21a7c34e8fbb0c6a3ee2006c21514862a0c528812d085228dc53c875114263a14922800d14c619d453d812506ba1bfc39689be808b33ac0d28751008a10a444b424386124fc2110c25f1c0e031a071c03703a2085437e86f709f6150460b82cf02961e8464d80e30465060637e818083a31bf42db41af89f61e820b1c4fb0a3e22a42a181850fb243bc9c88ab482b7090c0a6c0f701f629ea0a5c125096500de0c98036819f1bc45af403783a21c7c324834f019e00dc0188807030e1f941ce80f10516042c37e815c821713d44c5403783a2052c06786fd25920d3c3f280f10852494410a871f0c92147c246814d006e09e40b14037a4a20d3c3f292c9103e46dc94f85f30e3e165c0d18659085202a41f6851b0d82056c1ba91c304422f6c1c081af09b645941658007006e0b947a580cd021509e613c8c530aae325213cc2790aae0bde3a88ba684f31d445db414d960e07248f1414b8dfa052c0a681d124a21c7c324851b019e147c96493cb0a861f64877827923864a5c2ac80f123c62c1c66c81a5182109e602f88b91606031c60641d18a82064c37681870466048c37e82788183147c21f83b30182227a0b1c1850aae2ff20a6c05f19ad033e0b182f7013a4a7c38f8597069e0de436181531c56264c3c68659066a1b8494b93fb238648640a680cf03a10bde37e8163030e064c89f812304f305ec89f82790dee147c2468cd307660bdc26484c7092a1f243e5870f0e9610b471993b085ef147c44f854306be1f6464d87b30f86470c178c4950c16134421642cf8dee316a0b1c6fd059e00c40c9815f82c6057a167c19310ae09d437e80310152061c0c9851f091a0d3c214871f253e05341ce88970c92198c33085f301e206a4198881f0aae46dc44e83710322079c16582cf05a2097c9ac932c85bf110c61642b98fe20896293822485170d641454255814609520bcc52502f109460c28bf6842b09d410a414784ea051a02fc3ed00bd027e128809e85631c6408842a782ae20d2152c58b0ad50a7e9cf907285270d5c56d427f84fe2c32145c36706c63062144c6f719e10a1e2218baa85071bc4577427f99d21d4460b42798896110c6654277823a412a136c6e71286176c950423d8642179210eccf70252326a0acc44319d5047e292882482130de445140c38d860de46fa83450156030c962856c8187)) (q (ReplayFast.packedGroup 6 0x34537431b801a312218cc00d19490c560068c98860b00346614303801a331217fc00d1a210bf60068b3085f7003467742f7801a352216fc00d1a290b4e0068cf4859f00346a742bf801a2c62158c00d14390a7e0068afa85270034575428b801a2c2a144c00d12fd0a1e0068cfa8507003466e427f801a334213ec00d176109e60068c6e84db003463f425d801a3212125c00d18b108f60068c8a84670034646422b801a2ef2113c00d17cd087e0068acc843b00345e44215801a2d6a109c00d168d078e0068b6883a700345cd41d1801a28f20e4c00d14fd070e0068ab0837f003454541b3801a29720d7c00d173906a60068a2a830b003469f4181801a32ca0bdc00d19cd05de0068c1482e7003463b4163801a2cf20afc00d1a3505760068b3e82b300346a94149801a30e20a3c00d17d104de0068d1c82670034632412d801a307208fcfa71f660f347d740ad842e4d1c88a4057801a33ec02b80ad097e33da056c00d19f6047c0968c9b06be123410e852b00ae334c2d287450e1a4304056412d99a643040068cfb0a56015c2d88cff02461e7c056c00d19f6125422984c119e1015e669805719ee33a41d9812d161a1104091813301ae037c0568b768267431c9248ff2815b003467d818f161a33a40568c1704fe06945e58cdf089a070a056c00d19d233ec0c78b0d032a2a046698441015a33dc2b183b3024604cc8638fef089a04d466f86c90c0e2f2a099c00d19f633dc66983b30882153482f40ad801a33ec25f8057815a015c0998cd319e2337c1cd90568267003441e8cfa825f142c4194057801a33ec123800d19f602b40be84550a120654540818f161a14cc22680dd01ae337c67481a50c0e305c5e58217258a488c11d80cf222a167c89a825300ae15e2056c00d19f606545408533015a33c42848455025e113406e8cdf22b633a43038bcb258a488c11d412f801a02b4678824719f502b60068cfb0a6602b42a7846123ae037430a829f04762f2a096c00d031e33ea056c00d19f6142c2849209241a4eac11d800d19f6143c540850b19be2f2c05680931e7d049e2c7922c823f063c586411d8dd62c32085c6eb19ed041e196911122fd038e0718100820714341a0410186f24902071c7072565033e1838f548197308468481a51a1901ee03d80cb21a60f6485d40cb87ba4f5a060c00d157d02fe34185ba815b2f2c2f68cde815300346a040a580da3c8204fc34b2229019607d80f7154d017e1bc86c30a32017c1bc851901520d2c2ac80ad020e085c88a810124da094c04f928e80bf0d2c2ac821710f60ac2005c6870a72054c361845522be12f425783e507ce01cc00581270b861ba43f2404586b20a4a01dc477098500de169803680730194099403786524b92018c993047a1eba00fc0d30059003601b8039001a00c4176801f031a064c05f805f02c604bc1a18553085213ec99391790ba2061401d81e3014a08349c18235000e047c066804501c210dc2a187d921de461c14140a5801a00dc018801f017e00e402f81630aa610a41a1917905da174401d85cb072a0d4c345936d032604bc27d8517031a029427384e1008a12e408c8443113e0a0a02fc037006202fc0c9818d001a007c176803900be0d0c9b6855308524c9c8bc85d10076078c065820d270608d4003811f019a030407084371151032e00680370062007c02f8553085202fc1a1917905da174401d85cb072a0d4c345803926da145c0c9818d014a139c270811f0972046406084fb1152074c9a281768183047c378810a80bf00dc0188193031a0bb40068039104608ac29292db0e6a43bc18288750d1e0da498e82bf0612160c16483631cc500c601c8031017e033a022c6f118f500c601b803106864cdc0c681930072011443784fb01ee4f9c39a90ef060a1bc45b540458de228ba018c03910f9003601c8037001a0c0c1a180bf008a00c40c985170cfa1b5496d86490e721ddc39388bb263a19b2022c6f1191100e601b800d09c60dbc02f8039072a063404e875f09e610a428e8045175e0614574875118e901169b69371171e2af43f48b66807300dc0c984e3001a00e405f80cb25b61cd487780e3008a063409b85212312224407380c081c7003401b84e3032600e496d873521de063429091871115032e37b8c8681831bdc5cb405f888a00da022c6f7186500e637b8aaa806f1bf401c8037020500e601b805f01c6003495e814718a6096c183880718aa20345708699187a110c0654037806e00e40df84fb25b61cdc3ed85230de2089c6754039806e148c071803100be061c1a7839d100e06a40ae868b09ea1cbc44e803906e21bc467584430a861f64877857516f100e6378804509b100de13a805f01c64af42118699101a14e4343825b060e201c00f84290a2e06a48bc86170daa17142e185b90c9200e4428811d02b64f9c39a873921de1ddc09680c1230e00da096c72715e104765098a630e5e29ea01cc517015200e43f285fb01e2207c89d8f4b0972139c0528209169a09e455c405f8dfa003437a80e300be02742148c1319ca2f1c3098211023a29f4136831716110476672809d182649448dc8b0880bf003402f40e3801a150437680e3257a04740a386fd059d047637e8541001a038c09582330a4a1bb412d83070d3206043438539023a462439787430512) (ReplayFast.packedGroup 6 0x192406e823703560b5c083828518c5017602e850d03aa2f04214864d071233220eac5b1021201742f88c4f04c20d7428682110ef21c9c32480bd0daa0c24183873124821a141ca8717199106fe02e816d037e302c3c6809d03832f046658607199106fe0b685d90b6204241968355031e113406b82d7037e0de442d92bd02020c2c58b867504a6073c35c82b6837f0b5c1aa85f117de306c282870b034e1f345d0416d837e075454785b102120704546805d14ea05b450a85f114a600dc1ff8a45257a2a220eac1d50de629d20edd1d7274107560cc81be838306fc37c819914e905b60c781be82130424648816d0df2329a0b6c16d06320654532818f15e607042268ca1193e06943038bff17720d3442d41c182da0c640c78af3032a042464885d90be20e3c2608c3f0afa1214651416d821232443798ca88213066418c40e38cc202f2061c3ab1e620ea2056c81d014718e431b9078811b0ee40ea4071868a1b0c12a83790186085c0848df50ae644d4129808d0c32028c2ff81db01c628b4061810906f209543618df50ae644d430c85ff0432066407180710df229da038c6bd018604241bc82550d8637d42b991350c3217fc10b8253068a023405182190332038c0b6853500e20ef4056808f0bc6140c37c8a130bd210f4011824508a213c42848a7b08a64af453e416d94f21be454f40e381c6095436183791bea15cc10b82530212030c1a2808d0146076c5c680e30432066412a86c306f237d42b9821704a604240618345011a028c03883bd078e44d4056808f08f61cd437c90ef160a325445592bd19c9038e12a86c306f237d42b9810901860d1489a80ad011e038c283816d08f61cec3d8827282db030c10c8199042e1b0c1bc8109068a09546fa8573011a028c1e39135015a023c11980e30df2324c297847b27461cd2071c2550d860de46fa8573042e094c08480c3068a023405181db1712042410c819900ae0de412a86c31bea15cc0618345226a02b404785050afe1cec3d8810904320de410b82550d8637d42b980c3068a44d4056808f02da179c11c81c101c508ce10c819901860d14084837904aa1b0c6fa8573042e094c04680a300e20ef40ed87048433095436183791bea15cc10b82530212030c1a2808d014601c41de83c703b644d4056808f0c3217fc0e7860b08ea08640e982330df20a2a119c357051e08cc37c828284671af429785e9087a0f84011816d230a1be42b687ab257a0c5412f87b30efa0b4c1af842d0252123c15d40a38a7e028a101c32f067208720d3d1250e4d02be1bc81a7015d076628393fc839b4eb413783371df1071611f8449195506360cc811b823606340e2823282371a2408d418d85c2076408d82db06d60e141e283090616063431e858d01a6082c1018595039a1a3c02d42338006074c0ec818d02c63924313815884271434001411b85c60664001811b0bfa074c1c881c58dd606ba08dc37103260b6c12783c7070a06340cc830906860b1c16481d902320f140e98213035208540608507022a03dc39a873f21de204497c81af0d32016c8db85eb038a4d74324811b10bd089e3758232828f089c375814687bf0f7c5a48b8887bf17ac2f48b44878f0dc493a424f849e48da0adc3c710d505360ad814d14a10f1e0be804721e50ed61d393ab10e10e761a59354872f03e413643958bee196a1c7c533097e21121c4c18716010e1e3798b4086ff1bac670429988a620da135c34504d6197414c433787a23c22137c3dd04dd0bce37c83048133000c04c816285834c2c20e42b580b60f1a0aac155107e101447342b39d5e3acc1eb8eb6850f12849d3423f88920484590422596de0b5c5b1421b9b4248b210cc17b0df206120c3c1a51995055641f815507b20f2c77d41559dde0f4c856412b8776484420e40a5814a0072089c31f0aa902660c28337034a0d02046c219013202341f4888481eb115409891c722760a9c241855f075503ce29a853b0d0e08fa05dc32d0f9d025e29a8313042e086c4209240809b115422e81128067037c7674001870e000c1bb92450cea3a140008185060a06340958287059e0b5c1aa81250766149c24c87cb0f2a1e0415a82f306fd00061c383890df2491433a853d06f6450c30586c306ee05c40aa818d051205ec1698315088204941d9852709321f143e487370ece20243878225087210b405b828307be13241f183bd030e072419d90fd204611ec17d80f301ea144427884590582013432180010e421d343958097017617ac15980330d990e26001818d02550e1e0c680030dd90e062d98ed286fb3b4c83083d520e10dde0c7800302be1be40c6827e863b000c11341d1845a282c0c781d0845b08b418e8a36845b08b43798a40845b074429a920506ee28d451d92bd146200dc51985f10df228fa01bc121006e08b4312437783a214d49028a3506be4fac877878f0df228fc2f8838b14650c760cc81d082cb05947f14027863a009c14b4373800624ca051c345064a200c40580a306d9045e37c82ce8097045c00c823b0c2a012a1b6c3091d3507c61e087ed03e10da606e80ce80bf030c02f43658a56048c206400d801a2a8a001c00d00050d6e0068d9886af00349bd4353801a4d821a7c00d19790d260068ba28683003461b4337801a34c219ac00d155d0cc60068c048647)))) (q (q (q (ReplayFast.packedGroup 6 0xbda04bc003014a051c04e86bb06d6025a04ec003014a02344e780a902b2064c04e81c3031a03dc1a98493060502a605289cf011a000c375836703a60bb40c9809d066a063407b830502420b541308691028a4a9c0d58079234d0296000800302c61bac0ae409d8006025e04986eb01521d440a44093830a1d441a0408d8006089c11e407d81ee03e45d64071839a0052031c155002901769e7801480930e6c00ac01500ba09fc03e8cd500c6333c02484bb01e5012600a805d04fe01f466a8063199e203458085b102123334024816d00e2334c217852f1995018e00a805d00fa335413f85b100ba0054665810900ba00541bb8b0111561d0c404806300e2334c024816d06760fb41af91f90c9217a4295812927fe03c43d6874b091a141c35e827f029e10f493e816707320a146664063802a0174664804902da01c4669833b04fe01f466a853500c61d0c39b90fd199a113432b4063802a0174246827f00c6025a038c071011a005402e827f0092052a046c01500ba09fc03e8cd5011a11342ec408d802a017413f84c100ba0054666827f0092153404688290e721ef40498453097e333a049c04902da005402e808d189e03f4280827f00fa3354236864924fe4c840d6830703464902046c01500ba332c13f807d19aa10a45e082f506f20dec6058751160101f600a805d00fa04241b0808d199e19e41bb8b010126258c666409380ba0054049408d802a017413f808d012f063c580408d802a0174046809380e21bac669408d80ba0054666853102e201f4084804902da02342178cd2811b017400a8ccd04fe01241c7844d014901f602e801506ee2c0413f80490dd6334c2f8807110521cd487792f9023210540a58ccf089a1a3c25f826e80e3005402e807d04fd01b60da940280c722ac20a81090b62018a02ec1990006057c02e86eb026d01761bb82bf00ba04241af804902da000c0af850706de096c16f93fd0d7604ca02ec04902da000c0af850706ee0afc08d812d06c61bac09b869905be4ff42d2836502661d0c17f8737011901260c98015032a09fa022c455244500560c38195002a01241bb81870b6201742f88109098212fc32581110afa0b5c09a8b171ed500560228377002a1be460f8b1b03aa341a022c187009214d41bb80150a16113404e816d21fe1be42a780450b62195c25f806d02110126379801518420ddc58e8d0d0092032c37c831705ce347c5ea820f0aed01760c3819500b901b60c382d7020e343c074818f162900560c3819502da06440c18379030e025c1ac844d002a34040df850505ea20b4630401582da1be40c8818306f2061c04b835900e2113405d80931a0e0bd462f80151a061404416401583060de40c385352286186437285c10322113417a8c5f00e2025c1958223002a01b415e82d902fa03a468240bb830e0644226816d0df2060c1bc809706b2069c2828d0705ea02ec62f41a7830e0644226816d0df2060c1bc809706b201c49f987370f22181c68382f50716317a0c8c187030614d404b835900e20cac0ca816d257a16c432b810905ae03a40838d0e830701c40c186f31a12061c68686070465060e0c386f30df2347c031844d071d02760ca8186812f1bcc04b85c9030d025e0c3818f06f2061c0388b130df22c6c04e882b1622181c0b640718de601c45ea86f3012e1be468f4097830e06540b686f300c60d3493f86490cca198c1c78c691a26035c4d781e5021101c60c881870a6a0de43728675012e01c437c8bd30be24af42d88ba9034e2f42038c6f9030e0de40c185350dca19d40388c67257a16c468b81a79372042204bc187158e060c04b4191831e061e00186f902bd059e6648ccf0b0a332a0a5c18f014a066466640a5814a06646648b01030e302a052c5f1014a066462740a582da1404286930d0e6a1ce487787bd014a4a042a8834d02062dec0cc878d0c922c0466a81a726c647ac97c8109199e02dc08c868d03ce12fc25a81ea814b05b40cc81c080fb17c426092c900ba1874031814b2542198c26092c902da017430e806302ce333c1bb8b0100fa0d9c9fe82d105aa141435a81091992199c3e8407da59218742f892a10cc613040b6805d00c6059c667880716020d9c9fe85370a0a0424664844d264217cc1d08191014a01f42df86b082cf1304964805d0c3a1bcc031414b8de6313a031c063051e05b2031cd19026e0acc68f850d0be231a419982b71a26140487e816702961ce439b8649021212b43c8807525021b5466a8bd506120b64031828d023230849ad8b84856f04dc2f88c6906664db466a82d901d21722159c1370df2066466a428f832a04da142c4c1090d09ce26b902084df14cc1a8423f8a1a1b04071807b279e151c1e085690ace08fa071c3a72756038a12ac2b304aa3e9c1ee8faa84ab0f6c1ec8fb2849f3ee475a83db1f5108fe8a6800f00220e0a112c22500aa08fc1228ab7024a2af2122c12302422d9a112c1c5044a01547b5423f87e23dc208fc23f023d00360068397036508fe11f8fb107963eaa11fc3d107ae3e9211cc3f507e63e9a119c19502d902f605e800283ab069468541bf8df2342a04bc6f9163501760b685d9037e025c226805d0b6204241ae85f105ae075402c882d0a0a2f3a0eacba90e16317a04bc16d00ba16c4084835d0be20d349449281012e) (ReplayFast.packedGroup 6 0xc179831480670b9489793d90029002e03c8029000601b401782eb05ca1bb4000800b006600c481992bd0d0e14e40f785c5225e07b402f84b9000a3f54026813d1f1900ce0fb86af2061002e03c8029000601b401782eb05ca1bb400081cf005618dc01986a5001500ce83582070b0e00c41b4825a806304d41ad8fd4801701e417286ab0d5e174c01883ad0756144401981350a72002c8ec807303e500ce500835b1fa500c602391c7273900ae0cf82e50db641e404686ab0d4a174c2dc81fd091a096c841908520260c442c5863b0b6a116c29485d7003900a6001806d005e0bac17286ed0002173431c8635006200a4019906d011a419412d8687225e48cc84290351b423b5c10385a700a600ac82d85870816033a015c02b0b020f6c255807e8067000c10d803300f201047a3905e80833d1c020403381223d1c01940919da2417c0409230805300c4001808f0052088c05086390c6a41b406f8ed6811f0f5400a408d826a0d6c7eb402980520ec431c802f011a07ec768408d800618d42e680df1dae3b1c2ed926b037248b4020c40902760052014c3b10c6a18e42e6800300da00bc17286ed000206ac014804104b61a1c29c83070626023450084b909ce117400a808f01223b5c30a813a8123020c04080d501b61332047d06d116a20bc768408d80da00bc00182e5000200c431a80230c72173437686c300be3a8406f801501da41b445a91b505f21c0202fc2671105010609a835b1fae3f4475d8a39002a0f347e640318c6a000c036802f05ca1bb4000837913264af409a835b1fae00c4111821700823f3c02f81ef03ea3f0c0148eba80bf085c001806d005e18e417280010dda4af41ad81351fa20de497540418fda489c1294031a36a3f3400a9211079a3f3a017c00300da1bb4000808d0df20a2c020821d0bd6023c049831500be4af40bd82d3025200bc01881351fad00c604c9120805f000c03686ed00be4fec33f86750002023437c828b01260c5495e82d30252010410e85eb011e008c0bc817b13260de41af820305121b0c0188099064218044d080af0bae02dc0e78d550e861d143b388090efe1c3415d830104be0984131826504521fcc192824b005e0d1c0e4850701221b34152858b08a60a6c24d40998ba6166c10287ed013900c69fd867f2562138484080310c5e174c83c405f80da000404686f90516024c18a835f0082087400186ed02ee0264211805f05a50266305806d011a1be4020821d02ee0844000828b01260c541af85eb0406054435e80030dda05ec05080b9049a06843c2876f05a61d2434380c7055a4212049c08f00da023402082030df20874000828b02a21af400186ed06ea470c073868902f6182c0bb8363042202e43c282490441023e036837280bf06840bd404180da0dcc001806d0dda023437c804102ee000414592bd05a6086412580e7062a0d7c02f81d90391017e0368001011a1be414580030dda01040bb92bd05a60c5409482190496029c3cd809f00be48b416a8423026a3f2a020c06d011a1be400080030dda090404780a705160dcc04c8315012605ec05c86130082108c16982b9002901061a586210b82174435b86b30082145423c409986961a648e18689027218840b781e10ba20b2c394820a8127000c3768373014e054c36181b502d6443c43c8e4104d60db407f81050626177c2d1866907f2068c04087ef0dc5023e03680010335023604680010006058c03686ed00ae0dcc04981170246023c0628305026a026a047c0030002058c047806d06e60264046409b85ae3f2a04cc003068200040b18185013246e4055820f221d024e036800306e61bb402b808d0002058c34c825b060a0c44183831305ae04847e58093036a1e9c88782970cd64772049c00300da1bb495e8001011e058a046c0010006058c03686ed00ae08f404692bd0d320d0401b8304811b01b40008003047a015c16c832902c603a408b406d800602340e982ed0002000c046816300da0dbc04d8193066a08f407b81850a5e0e1419f831d012606342ab830481371c74036408f81260c72046c06d06de0004046808f067a3d32047c00100da02340c9800309c60bb425b809b031a48148e186270fce147405081df0232016c8db80a501520d2410f808f045902a600080a50bd609da052c29302e609f43a8825081370004036808d26820c9c18484b709c6064c1ad8135014a0a4c0b981b304ba09f418d81790a0e17ac303875106be10bc8c4827904a24ffc13687430e8a49cc04d80f110121c3493b80150d9a00641d98649074a125422887d2814b01b4271800106b6064c052829f016a0ac2052c00100da0234271813506b64d0418584b705da0dbc0c98179014a0604191834f045604543a88735066243bc3d987c302ea02dc00a825908820ecc17840a585aa3f2a046c36f032603040d484e30d7602340bc82150862078a046c18d0119027609a8fcf012f0ecc00a408f86c60e7a046d1c30c4e07a43f3406d814a000c04b833f266e01b40468193139e023c37581d3060a0614176913905aa183c311904c811f0d4c0ac83031136070a036c09700060ba435d83130326023c0ac81af038606d4887806d03ba2e4a047c2e903261aec1898097067e4cdc00180a50dd614c40e98305066a4624887806d0e86023c335873702c2)) (q (ReplayFast.packedGroup 6 0x337c3798d3480bb037c02e406b80d602ca08fc11f20a902ee2da80ba811742cc77f808b218d032e0659060823f3b44045905e823b10740808da0823744f47654119823218b482e80991db1046608c808101223bc208cd0af01323bf208bcb090242325a08ac2d716cd035e1728134809f013c239855d01ae003c8a54113a5ea19c4927410d9d6e02347584109821a042404c80931dc904368458ee1002a4272084cedd00fe423a083cff501323f9a082c6af0461040e37c838681ff047458740fd8126005478240f7a1b2026478940f58126005478140e581ca427a079cf0b01d342f400a90e481cf026485e40e59dce026484840db944e0b5c51240d78abe0e8c1f540d580b203e407d8a0e81a32a9407b80a5990203e452f407d80fa0742006c3b7275610ac1d3855d01a20034017937f027a023c31a90d5219645547fb400d81a20e9c2ce842b241a4eac2d09173076e029409e814301aa00bc86c800d033205342a486d1201a436c14086cb14be216464040d59e7a43941f990d281a300342a683a70aba0ea4002842b22960102052c0a51e25033e01186371c5d032e769808b20ad031e29984bf27ed031613d8fb68183048402c40b580e2018c26083ac81672d8416a8b548063082c10687ed0061021600b87a2803f007c807403b8a66457a00fc01f20220214763808f201602cc042801f20223b1c03f900d002a4024047900b0d9e380405a83fd080e128409e8f790a9a00ea05ac01f202202147638015201246b405a408581be0214803801f20224034049808d2012402c8e68655245e405c80090190c761ea400f90110b5612342528fc30177004c15791f2810b007c80882d101be021480640b387863f0a042c093011a4024805803d00d2021489e8204803f02cc80580bb1d8e0004060900d0102402403684bb003d030605d80df1d8d02ee059900b0116402490a8f7902861abc80340b982d243ea05ac13d1ef102ce000841f1d8e02ac80680992012164c25f84c122d202be00283ac8157153400040a995fe1bac57e40a7814e1bcc08540a79aa21be467c40a59e020fcc75540a1a266018a02cc2fd014202ac17e85b115f2029458380a91592029c57382fd032a016450c40a78006029a055c6f3166902a600b80a79666029437c8b06814b066417e40a183322c1a04fc03d0185027628480d0802b0f6c00a409b8882005204cc3d90029024e1eb801481230f4c00a408d87a20052045c3cf0029020e1e6801481030f2c00a407f87ba005203dc0df003d009e187802680db164c8ce40038be2000a02cc2d700b101ae16c82d716a501867da82391e3d017e00b860280ab164c027404b80220182020c015070245cc1be4031a3ae018a014c04100520592015c13f1d75005e01580df002d006604180810031005e001802b0a9a0d344038017000606542f881111f15005e109834d0daa000c01585470096362c02a867100be000c015844d032a084c1a686c102261c0424180310bce17d401184f107d6001c00b810c80ab000c01585470426000c015834d089a0ed4025805f002a1b04089805509e244b42fa808b031e035c1f58237000e003c00b829103fa4f3c8a6822f05ca04c202ac02b01ba4b12025c213069a44b4273802b0006137c109805f01ba035c424844d0c7e17e42fa84eb002a065436087b90be2038c3558111047e4f3c12782a7077e012c00c81b700a9017e001854d0055014e004801101090136319904c80831b5c0b2403397da2b8462981a518a100c610988528057084c001834d1b161ee49408429225a063c01593ed08260ebc01990f08057000c1a6821300563d2c139818f25021aac2f887b9032a04441c7803701b245dc018823705ca020c0408135110d00de03d80148063000c0ca87b90be24a04088834d042600ac7a586ab03320bbc2a780d303ca255c0188f891f1a18c47c84031800617c43dc819500a900ae00185f10f720654088842904260d34896838f2502362c0818031033200dc01585bd0d3a16fc0c780150082072c06c8237246e04d4112404180aa0b12015c195005600de9f68413075e43c40c78033800e001494380e08057044401580150f52015412a402b822200aa018c00304261744018402b80560052018c38f0be2044400a83b500561ea40f8402f888e0052015c11f076e111c45a4029827e050475a400b80ca2982000c00300da1bb400591c3084600bc000813506b600a43578fd280533f643178fd4801701b41b9802f000601b4172804d00521bb400080330df20a2c090800b00621aac100802b1d4d00c6175824b05ca1b0c0188fd51daa096c29c8ea101020c1c0728f8d01ee03ec0e482fb0fca145425e80f4801700bc001806d05ca013400080330df20a2c090802905d61bb403c800b005600c47ea92bd238e017c9c1859b046a48b402080e1033601ac89d80b28057176c17280030d561abc35285d30b7207f49c38127003a02ac1b6845b026a3f4a005c0330052000c036802f0dda000400581f70d561abc83b86cb005640d2019c02f000601b4172804d05d61bb4000805702c608f41ff8037059e4af41a0400b801600bc001806d05ca013401482eb0dda000471c907900624af412d868720fe00cc81982af00a6015c0b1823d0c4a0d02029c06d0df217ac2f4821d050602ac067404d80da) (ReplayFast.packedGroup 6 0x3c00d84190b26005a00dc001028e040c098911b001e05640aa801b0476005c2c985d30f16046403d805323ca0414059800f005e0184362807c8037446c2ca80168003008400d80010f52075c0939060802304845364001804200042dc80290021000600880210fae006c09d803d003e003c0b48023006e095c0008131186a1bcc60940018042004401e801f0252006c0008729004600dc12b87a5001e060c56b81231fa500de069802080470084069802280030084008806d0fae000426f921d006e054400d87a5001e04c40698663014e060c0c940378b72004401080298fae00040a884e10276003c8a08f7a80030044000802080470084008803d003e3d72000c0010fad006e010815f0022008c00781330042004401e8103006e0eb400d855d005100de22a93dc805348d40ba40238002027a010c011001e008c0708043005200841d691e10aba01c41e0815f000100a60c0875d00e10086008800f0046038420892a1004205a40148131032600dc020800f00524fe404d817c808300a4007802301c2004420892a1004205a409880a6806f01c490880ac806b351c3778d448047008c7694029801e04ca011c04100fe008c037915720e1008e0079061012241a2010c15302764832008c0290046003c00880d3083e0082008c023001e00447af8f6301323ab2008c029001e0042014c00f006e008c2e7800f006e008c0698f6501263d7a011c029001e008c0978069008200d40228185010e1ff491890e7012642fa022c0d90051008e014841f004501060079068805302dc014800f006e022c0708041026602e48ab4041801e00dc9fc808a8053003c01b808b0b7a010401486a502de0f02020c00f006e44c40454035801e008c4238023006a024c020913d2085010601180350132107c08d4035804644f481e4023801e05da010cf5f1ec202047b1401f80ce486a008c08b0c3e00840078011004600d4352801e807f015c513864116e100d60078034804716f416886b50792107c08182d1004600a201ac41f02f5008e87d914a8043003c34e801fa26205ba008c00f02664fe2007c14b002202ac0a2800f003e10948ab93f902c21a74039401f801e04a406f80ab0022052c06580550eba4e7402d80c7238d003e06f80ab030e040c06f8145015600440a980dd029644f400f9211007e48c422a800f000a02748ba804b09e24ed40898023258a081c1ef401f828a02ac00881530296010400b8023010a452c1e0800f008a115496386c109e1005e00f80410041004608180350022052c1d3801721f648c405580df0195005e00b801102960e9c05580df00bd00d600b814b00220e9c06e805d010a04e401a801d0bbe02ac06f810300a2044402fc0cb22624e72028c003221e181201ac14b00bd005e0558016803f010483c4017a0e2052c00883a7006a179c042801f029648b400b91f0806b18d406f80ab01e5008631790808023008488d803500821574008801f8c5e420430a905d002a020c76c923520cd0046010911b006a0104008814b003e43a42cb80ab0d61007e2ae857b20fe41e42d686dd0c2a166c2cb9059003e41f40ce863b00a21834294848d012e0f0483140519a46012469c40418c5618d483d40358262163c2c880bd0ba600844ae40118042446c0a580110c2a02ac0284011802200d40cc40118aba48d41dd914b0792040c0088005021e4e72010c55f0aba0544020811d22860c1c06482130041032602080dd02a2450c189830710d2052c302805d815605e2028d1731d1501060a48da100a203240a5800f22ea04741bc86c3008244f49088253063e12a2028d231008302ac0208da1020200d402e404182a21b0c06e814b0752001c002917500a248c4020814909e101060a583a90012158422f8041093e0472020c14b085601020ccc0ab00b9031e22a80c680bf15bc02f924c824304940908a1a832b012457a419383261be43798d428327015c3758cea8233046408f4191a0aa41640469052831f3b0475e80931d8903f678a80fd1de5063682f808320a9062e01783b6830f41c4769808f20c1061679d80931e79060e210817c83030604099886c830345cc1d3842b075215740e3807082fb025c86340c582520ad2045c08b018a3bb40408ef8818b022c0488099215502c605880c4816702cc37c837e808b057c022417ba136423404c8ee2808b054c0224179a0ea18ac8394177a0c241a40409056825f04bc85990ab011a42ea097c12f218e020c869412f8102024c8664001825e000208ec11d000102d605a8000813f027c00041758962000204ec09d000100ee01d8000818f031c00041738ef600020b8d27f0001030e061800082b7056c000416f84de0002071c0e3000104ae095800082db0b040004101820200020b5c64b000105a6391800082cf490400041658b6200020b1c4ef000105860be800080eb01d4000415f8a6600020aec4bb00010566260800082ab12fc00041538a1200020a8c5350001053e0c580008297113400041498a9600020a3c549000105162a380008277142c00041399ea6021604281ba826f15140004133848e0002098c199000104b609681311e0e024c78b4131802a026486e412da18a3bd403f90b88253063c0004103832a000207fc10301fd0286000854d0d460282093c08d20e102a609280a88167))) (q (q (ReplayFast.packedGroup 6 0x5c0aa93f90d461aa40068007026205640818129005a05cc20c84e707ca163c01780190006365400e85d10b7205b49fc803f0065006601d8027003201aa017c2cb017e1c42013c02f004e115c09180d4805b036400bc01102aa4fe400b401182aa001c00881590062014402780630fda042409f814100c2040c09490fb232e0102008c1550f5200b2006c0ab006e00340818010801b00dc01e8155001a1fb40038159006a04a40204011807a0044006800702aa056416685c70142042487d8141027e0182020c03100bd00de0aa8036807f01bc053403d8786003201bd3f9001900d600681550f5100460aa800d000e019c3d480ab009d0036003800d00223f34055800d00223f440408fce80673f447e780811f9900be7f08fdf01023f72008c02d0d461aa4055800d000e04c40aa81590066040c0178129006a003c03c803d0596004401b8111004a43ec90b81ff27be059c0534037865a00dc01f813f1f0900fe81c888d055e32e201ec00702aa003c0ac900503f20e4c0828457071a009a01ac6a30d52001c0ac8123024a00f402c80250532287c50881650dde2882017c12902aa00bc019802d0d461aa40068159007e05941218171006a01242698d2c807f071402480c1197100be0ac8123024a00bc094819500b100be0918033005a1a8c354800d048605c4094815502b20164024802e807b00dc2489089027e3e9201bd093027e3eb2019c103025200b435186a9001a04c40ac8037024622e402c8a13048603e40b88033161900de01686a30d5200340988155022e05941218cf902e2042a019c12300b2284c581845309fe190402482a2805f071459281650dde2c9a016c0070041009e7cc8f9501023e5a012c15900061c7c088400d801a005e003800e801b05540948135028e04dc00380d3018a00e4394815701da03ac006801703fe008200bc02709e206f4082829d040a19740f0801d0ab6178400b400d820600340038159031600da006c147026e02ac003802103fe055401681310d521a8c0fc8077004a4e1416385e1060e065c01981710df22fe2003c159008a02ac003842b22e64f1c381801f005e00340a780548057014c75f401380963fc403f8fec800f001c0ac8013233a166400dc0a30035009605890a0803700f40124013800e004c00d80450156056401d802e803702ac003815902aa00c40114013808a02ac0038147026e01a40ac91d702aa004c16e829d005e361c02187590cba016c0bf80230ee20f940c491668027040c0098007028e04dc0348159008e3c948d293dd25061acc13481db061e13c49a58016802701140558007008205648eb839902620554009810300560eb43ac9283053a03c4018803f02ca006a01fc0db007e0b5c08a829916c900ae023802f004618a43b8401382b200ec02280ab000e04a402a802e800f04a40ac921500da02ac02a89a3000e18dc00940078d4605648f08007000a01c40668101008a02ac90a806d00aa268c402804d005602440a181411edd00ae01586331d71013602689a280e3056403680ab23b501be09180fe80d302ac067406782aa4fe2030c9a31d5e024c75b405f8212013c165812d048a0aa455b405582aa016c0ac91e100a9002e03288b10015015e052827501f6034201fcb710002040c0aa800300ae00fc5b984ff0e72114c14a405d824602a2017c02f003d01560ac91d70156008c104805b026a0b0c3ac86b28083010402a909500fe426202ac08f01224272017c02f134604f40a180911fbd014e762808d1d8100be00f8041134604fc762808d1d7d007e017801f1f6202447d940438d6613b423e401f805e007c03f8fae805310049d5402380a205641e180530052010c1d680550822129c01140298252471c09a84a70051014e0ac8051245205540b283c30252016c05a928300350146029805080ab04a409a40538252055415a40518786018a027c18f020e005403f8fe4809702440478ff480833b8476f808d1dc9003e0078041023d008600780210322020404990628063003c01840418082020404c8ece80833b340489052807b003c31a906a8077040c088401380263b5c012809120c90096007906c8027004c1cc802501e602ac012801301ea03da012d3f902aa0002009c04b007a014c0278051007644f48228e3d00020f0c1dd8ffd210a004c3ad91590082057c24e815d027a100c8eb8fbf1e8240ac8cd80250af615740d8914b04ea207a020c00107863ff40208477027a3efa01dc051009600f40298e3d27f2455c00291e100760ff40994051807a430c9fc81552179012e01e8053009e38f402590c32262003c028404b90da057c02580c3000e00148a584e90aba0e9c238815a80a73a7c73485930555014685b8fe901ce050435780e4807b00f4027cef1000201160aa8044807b01fc01e8001009e02ac02084771f6a04f41e18ff6809f01fc24684a3094a42140558ff7027a44f47da90411e4a02ec31d90de8097013c381404582b201068a683c10aba02ba01ec07f0b9a03a405590b68033003c2e9817309ce0f9c1f2801901de09c404440379f0a02047c3402f821a3aca014c029015603841d692830aba0a840114029807a4674941855d246a008e08e801a8043003c0c6906a803f023c0468eb28037446c00d80d9003e003c2c98118803f446c00b401ba236) (ReplayFast.packedGroup 3 0x3c0aa801102b2004c9418131002a02ac00386af009e04ac01f40158156001c357815501ae008a009c155000a4532008c00f002202ac00386af00c60564941804722ba00a42098155026e005c09480ab000e1abc0318047003e05648eb86ad0d4e055402d8013002a0ba4171816300ba115a00ac015007e499c0b34013802600aa00bc009073a02548a74011801e05644178010802b015c37c814c8023001c3578020801f001c357801a801b04f47d980151f4d001e0558007002205549fc8129002e003415a800e801b004400b815527f2001c007800d002204a400381550072036407680eb02e60f9403b40178022)) (q (ReplayFast.packedGroup 2 0xa400f8137050e0be2006c00701561abc0aa800d00221ea40104011a5fe026403f9058801b001c00786ad004a02ac357801100f2003403183c3009d004600780070d5a1c7c012816b000601d405586af02b20044835862f031a48cc837401181fa3bac759814d08ce1bcc0328c82801f04a400881550f52) (ReplayFast.packedGroup 1 0x202ac00386ad0d5e056400786c104263d2c03a800302d602f4012871f061a00340718005029a1bcc0054005a50600140048599233a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28146 : (runProg 6 (evenMask 217) (s28146,get4 s28146 0) p28146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h44 h56 h64 h72 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28146 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R (R Z7489 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z1035,Z4708,Z1035,Z1035⟩,⟨Z1956,(R Z5524 u103 103),Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R (R Z6354 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4224 u103 103),(R (R Z7678 u24 24) u88 88),(R u72 Z173 72)⟩,⟨Z1327,Z5146,Z1327,Z1327⟩,⟨Z2183,Z5636,Z2183,Z2183⟩,⟨(R u124 Z3028 124),Z6586,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z492,Z4403,Z492,Z492⟩,⟨(R u29 Z1477 29),(R Z5258 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z757 80),Z4534,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1638 80),(R (R Z5377 u20 20) u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z7216,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,Z7525,(R u65 Z34 65)⟩,⟨Z1091,Z5072,Z1091,Z1091⟩,⟨Z1983,(R Z5550 u100 100),Z1983,Z1983⟩,⟨(R (R Z2836 u103 103) u120 120),Z6442,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4254 u20 20),Z7709,(R u72 Z284 72)⟩,⟨Z1359,Z5172,Z1359,Z1359⟩,⟨Z2220,(R (R Z5664 u100 100) u103 103),Z2220,Z2220⟩,⟨(R u124 Z3082 124),Z6666,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4440 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),(R Z5791 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5421 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,Z7245,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,Z7607,(R u65 Z67 65)⟩,⟨Z1148,Z5101,Z1148,Z1148⟩,⟨(R u56 Z2036 56),Z5589,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2928 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4294 u20 20),(R Z7751 u44 44),(R Z325 u8 8)⟩,⟨Z1402,(R Z5206 u20 20),Z1402,Z1402⟩,⟨(R u124 Z2280 124),Z5697,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6771,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4474 u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1529 93),Z5312,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z5831 u103 103),Z2435,Z2435⟩,⟨Z3460,Z7022,Z3460,Z3460⟩⟩,⟨⟨Z927,(R Z4623 u103 103),Z927,Z927⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5454 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),Z6196,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3715,Z7284,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4190 u20 20),(R (R (R Z7653 u24 24) u44 44) u88 88),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5126,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z5609 u100 100) u103 103),Z2136,Z2136⟩,⟨(R u124 Z2983 124),Z6540,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4351,Z7812,(R (R u72 Z402 72) u88 88)⟩,⟨Z1444,Z5236,Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z5724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z6831,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4511,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5352 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z5980,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7138 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z971,Z4668,Z971,Z971⟩,⟨(R u45 Z1873 45),Z5494,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6252,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3767,Z7345,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R (R Z7502 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1039,(R Z5057 u20 20),Z1039,Z1039⟩,⟨Z1962,Z5531,Z1962,Z1962⟩,⟨(R Z2786 u120 120),(R (R Z6404 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4230,Z7688,(R u65 Z221 65)⟩,⟨Z1331,(R Z5151 u100 100),Z1331,Z1331⟩,⟨Z2187,Z5642,Z2187,Z2187⟩,⟨(R u124 Z3032 124),(R Z6604 u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z504,Z4418,Z504,Z504⟩,⟨(R u93 Z1485 93),Z5262,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z5760 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z6863 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z806 80),Z4547,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3595,(R (R Z7230 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R Z7547 u44 44),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R Z5081 u20 20),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1995,(R Z5560 u103 103),Z1995,Z1995⟩,⟨(R u56 Z2841 56),(R (R Z6456 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4264 u20 20),Z7733,(R u72 Z288 72)⟩,⟨Z1370,Z5178,Z1370,Z1370⟩,⟨Z2229,(R Z5671 u100 100),Z2229,Z2229⟩,⟨(R u124 Z3092 124),Z6696,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z531,Z4450,Z531,Z531⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5801,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3384,Z6957,Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4594,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5433 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2578 49),Z6132,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R Z7250 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R (R (R Z7636 u24 24) u44 44) u88 88),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),Z5110,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2044 56),Z5593,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R (R Z6486 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z332 72),(R Z4310 u20 20),Z7770,(R u72 Z332 72)⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z5708 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R Z6799 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4482 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1533 93),(R Z5325 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),Z5845,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3465,(R Z7061 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z932,(R Z4631 u103 103),Z932,Z932⟩,⟨(R Z1817 u103 103),Z5459,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z6204,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3721,(R (R Z7320 u24 24) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R (R (R Z7660 u24 24) u44 44) u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z5130 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),(R Z5616 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2987 124),Z6552,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,Z7833,(R u65 Z441 65)⟩,⟨(R u124 Z1452 124),Z5241,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),(R Z5730 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6839,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z708 80),(R Z4516 u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R Z5358 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R (R Z7176 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z985,Z4675,Z985,Z985⟩,⟨(R u109 Z1917 109),Z5502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),Z6262,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3794,Z7357,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R (R Z7506 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5061,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨(R u56 Z2796 56),Z6414,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z255,Z4235,Z7692,Z255⟩,⟨Z1348,(R Z5157 u103 103),Z1348,Z1348⟩,⟨Z2209,(R Z5653 u100 100),Z2209,Z2209⟩,⟨Z3037,Z6615,Z3037,Z3037⟩⟩,⟨⟨(R Z508 u76 76),Z4427,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5268 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z5769 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R Z6867 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z813 80),Z4552,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5398 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6062,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R Z7234 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4139,(R (R (R Z7571 u24 24) u44 44) u88 88),(R u1 Z42 1)⟩,⟨Z1128,Z5088,Z1128,Z1128⟩,⟨Z2001,Z5572,Z2001,Z2001⟩,⟨(R u56 Z2846 56),(R (R Z6464 u24 24) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z292,(R Z4270 u20 20),Z7739,Z292⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨Z2237,Z5679,Z2237,Z2237⟩,⟨(R (R u124 Z3099 124) u128 128),Z6755,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4463,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),Z5293,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z5809,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,(R (R (R Z6975 u24 24) u44 44) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z907 u20 20),Z4603,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6171,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4171,(R (R Z7641 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨Z2083,Z5599,Z2083,Z2083⟩,⟨(R Z2969 u60 60),Z6504,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4326,(R Z7778 u44 44),(R u72 Z383 72)⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z5712 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3205 u128 128),(R (R Z6821 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4492,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1552,(R Z5335 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2490 49),Z5862,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,Z7085,Z3491,Z3491⟩⟩,⟨⟨(R Z958 u20 20),(R Z4648 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,(R Z5467 u100 100),Z1824,Z1824⟩,⟨(R u124 Z2663 124),Z6228,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3737,(R (R Z7335 u24 24) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,(R (R (R Z7667 u24 24) u44 44) u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z5136,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5623,Z2170,Z2170⟩,⟨Z2991,Z6562,Z2991,Z2991⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5736,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6843,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z724,(R Z4524 u103 103),Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5366 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6008,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3543,Z7180,Z3543,Z3543⟩⟩,⟨⟨Z1018,Z4688,Z1018,Z1018⟩,⟨Z1937,(R Z5513 u103 103),Z1937,Z1937⟩,⟨Z2759,(R Z6268 u44 44),Z2759,Z2759⟩,⟨Z3823,Z7364,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R (R Z7510 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,Z5541,Z1973,Z1973⟩,⟨Z2828,Z6432,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),Z4248,Z7699,(R u72 Z276 72)⟩,⟨Z1355,Z5163,Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z5658,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3044,Z6624,Z3044,Z3044⟩⟩,⟨⟨Z512,Z4435,Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z5272 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z5778 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4566 u100 100),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1712,(R Z5407 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6074 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,Z7240,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,Z7578,(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z5093,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2031,Z5580,Z2031,Z2031⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z6471 u24 24) u88 88),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z320,(R (R Z4282 u20 20) u103 103),Z7746,Z320⟩,⟨Z1385,(R Z5197 u20 20),Z1385,Z1385⟩,⟨Z2241,Z5687,Z2241,Z2241⟩,⟨(R (R u124 Z3104 124) u128 128),Z6760,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4468,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),Z5301,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R Z5822 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z6987,Z3454,Z3454⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2602 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R Z7272 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4184,(R (R Z7646 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z5120,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2973 124),Z6526,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4338 u103 103),Z7803,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u12 Z1425 12),Z5230,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),Z5718,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,(R (R Z6825 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4506,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5346 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z5942,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,(R (R Z7107 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z967,Z4655,Z967,Z967⟩,⟨Z1831,Z5476,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3758,(R (R Z7339 u24 24) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4214 u100 100),(R (R Z7673 u24 24) u88 88),Z141⟩,⟨Z1316,(R Z5140 u103 103),Z1316,Z1316⟩,⟨Z2178,(R Z5630 u103 103),Z2178,Z2178⟩,⟨Z3018,(R Z6574 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z472 12),(R Z4390 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1473 29),Z5251,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z5742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6849 u44 44),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4530,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5372 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,(R (R Z7203 u24 24) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z1025,Z4703,Z1025,Z1025⟩,⟨Z1946,Z5519,Z1946,Z1946⟩,⟨Z2778,Z6284,Z2778,Z2778⟩,⟨Z3849,(R Z7378 u44 44),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7490,(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),Z4730,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨(R Z2783 u120 120),(R (R Z6356 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z179 72),Z4226,(R (R Z7679 u24 24) u88 88),(R u72 Z179 72)⟩,⟨Z1328,Z5147,Z1328,Z1328⟩,⟨Z2184,Z5637,Z2184,Z2184⟩,⟨(R u124 Z3029 124),Z6592,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z495,Z4404,Z495,Z495⟩,⟨(R u29 Z1478 29),Z5259,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2337 45),(R Z5754 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z6858,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z758 80),Z4535,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R (R Z5380 u20 20) u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2526 49),Z6038,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R (R Z7227 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z4123,Z7529,Z35⟩,⟨Z1095,(R Z5075 u20 20),Z1095,Z1095⟩,⟨Z1984,Z5554,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6450 u24 24) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4258 u20 20),(R Z7713 u44 44),(R u72 Z285 72)⟩,⟨Z1360,Z5173,Z1360,Z1360⟩,⟨Z2223,(R Z5666 u100 100),Z2223,Z2223⟩,⟨(R u124 Z3086 124),Z6680,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4442,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1498 93),Z5280,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R Z5795 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,(R Z6925 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4588 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨Z2575,Z6118,Z2575,Z2575⟩,⟨Z3644,Z7246,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u103 103),(R Z7612 u44 44),(R u65 Z68 65)⟩,⟨Z1160,Z5104,Z1160,Z1160⟩,⟨(R u56 Z2038 56),(R Z5590 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2933 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4295 u20 20),Z7754,(R u72 Z328 72)⟩,⟨Z1406,(R Z5207 u20 20),Z1406,Z1406⟩,⟨(R (R Z2290 u76 76) u100 100),Z5700,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6772 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4476 u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1530 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5837 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3462,Z7039,Z3462,Z3462⟩⟩,⟨⟨Z928,(R Z4624 u103 103),Z928,Z928⟩,⟨(R (R Z1813 u100 100) u103 103),Z5455,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6198,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3716,(R (R Z7308 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4192 u20 20),(R (R Z7654 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u29 Z1266 29),Z5127,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2144,(R Z5610 u100 100),Z2144,Z2144⟩,⟨(R u124 Z2984 124),(R Z6542 u44 44),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z406,Z4352,Z7813,Z406⟩,⟨(R u124 Z1446 124),Z5238,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),(R Z5725 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),(R Z6832 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4512,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5354 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z5982 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7145 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z972,Z4670,Z972,Z972⟩,⟨(R u45 Z1886 45),Z5497,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2720 113),Z6256,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3773,(R Z7346 u44 44),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7503 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z5058,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1963,(R Z5532 u100 100),Z1963,Z1963⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4231,Z7689,(R u65 Z227 65)⟩,⟨Z1333,(R Z5152 u100 100),Z1333,Z1333⟩,⟨Z2188,Z5645,Z2188,Z2188⟩,⟨(R u124 Z3033 124),Z6606,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z505,Z4422,Z505,Z505⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z6864 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z807 80),Z4548,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5392 u20 20) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6054 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,(R (R (R Z7231 u24 24) u44 44) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,Z7552,(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R Z5083 u20 20),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1996,(R Z5561 u103 103),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z6458 u24 24) u88 88),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4265 u20 20),(R Z7734 u44 44),(R u72 Z289 72)⟩,⟨Z1374,Z5181,Z1374,Z1374⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R u124 Z3093 124),Z6725,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z551,Z4451,Z551,Z551⟩,⟨(R u29 Z1502 29),(R Z5287 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z5802,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3385,(R (R Z6971 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z883,Z4595,Z883,Z883⟩,⟨(R Z1761 u100 100),(R Z5435 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),Z6140,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,Z7251,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z87,Z4166,(R (R Z7638 u24 24) u88 88),Z87⟩,⟨(R Z1170 u24 24),Z5113,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2047 56),Z5596,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2953,(R (R Z6488 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z334 72),Z4318,Z7771,(R u72 Z334 72)⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R (R Z5709 u100 100) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3169 64),(R Z6811 u44 44),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4483 u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1534 93),(R Z5328 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2476 80),Z5846,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3467,Z7082,Z3467,Z3467⟩⟩,⟨⟨Z933,(R Z4632 u103 103),Z933,Z933⟩,⟨Z1819,Z5462,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6218,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,(R (R Z7332 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4203,(R (R Z7661 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5131,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),(R Z5617 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2988 124),Z6554,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1454 124),Z5242,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2324 109),(R Z5731 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6840,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4519,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1581 93),(R Z5362 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6000,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,Z7177,Z3536,Z3536⟩⟩,⟨⟨Z986,Z4676,Z986,Z986⟩,⟨(R Z1920 u103 103),Z5508,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),Z6264,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3799,Z7358,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R (R Z7507 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),Z5062,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨(R u56 Z2797 56),Z6416,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z267,Z4236,Z7695,Z267⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨(R Z2210 u44 44),Z5654,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3038,Z6618,Z3038,Z3038⟩⟩,⟨⟨(R Z509 u76 76),Z4428,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z5773 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4556 u100 100),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5401 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6064,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,(R (R Z7235 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R (R Z7572 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨Z2002,Z5575,Z2002,Z2002⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (R Z6466 u24 24) u44 44) u88 88),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z293,(R Z4271 u20 20),(R Z7741 u44 44),Z293⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨Z2238,(R Z5682 u103 103),Z2238,Z2238⟩,⟨(R (R u124 Z3100 124) u128 128),Z6756,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4464,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),Z5296,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z5810,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R (R Z6977 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6172,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3680,Z7266,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,(R (R Z7643 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),(R Z5117 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5600 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6516,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4327,(R Z7797 u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1414,Z5222,Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z5715 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u128 128),(R (R (R Z6822 u24 24) u44 44) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4494,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R Z5340 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z5868,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,Z7086,Z3493,Z3493⟩⟩,⟨⟨(R Z959 u20 20),Z4650,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,(R Z5471 u100 100),Z1825,Z1825⟩,⟨(R u124 Z2669 124),Z6238,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3738,(R (R (R Z7336 u24 24) u44 44) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R (R (R Z7668 u24 24) u44 44) u88 88),(R u65 Z129 65)⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨Z2171,Z5624,Z2171,Z2171⟩,⟨Z2997,Z6564,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z460 12),Z4378,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),(R Z5248 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z5737,Z2329,Z2329⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6845,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4526,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5367 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z6012,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,(R Z7181 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z1019,Z4691,Z1019,Z1019⟩,⟨Z1940,Z5514,Z1940,Z1940⟩,⟨Z2768,Z6270,Z2768,Z2768⟩,⟨Z3830,(R Z7370 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,Z7512,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R Z5542 u100 100),Z1974,Z1974⟩,⟨Z2831,Z6434,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z277 72),Z4250,(R Z7705 u44 44),(R u72 Z277 72)⟩,⟨Z1356,Z5164,Z1356,Z1356⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨Z3051,(R Z6638 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z513 12),Z4436,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1494 93),(R Z5275 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R Z5781 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3353,Z6903,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4572 u100 100),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1723,(R Z5410 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z7241 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,Z7588,(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5096,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨(R u49 Z2895 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4286 u20 20),(R Z7748 u44 44),(R Z321 u8 8)⟩,⟨Z1386,(R (R Z5198 u20 20) u100 100),Z1386,Z1386⟩,⟨Z2269,Z5692,Z2269,Z2269⟩,⟨Z3105,(R (R Z6767 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z564,Z4470,Z564,Z564⟩,⟨(R u29 Z1510 29),Z5302,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),(R Z5823 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R Z6994 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z923,Z4618,Z923,Z923⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R Z7273 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R (R Z7647 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z5121,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2975 124),Z6528,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4342,Z7805,(R u72 Z392 72)⟩,⟨Z1440,Z5233,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5719,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z6826 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z671,Z4507,Z671,Z671⟩,⟨(R u29 Z1557 29),(R Z5347 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z5960,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R (R Z7110 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z968,Z4656,Z968,Z968⟩,⟨Z1834,Z5479,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3759,(R (R Z7341 u24 24) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4218,(R (R Z7674 u24 24) u88 88),(R u12 Z150 12)⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨Z2179,(R Z5631 u103 103),Z2179,Z2179⟩,⟨(R Z3020 u60 60),(R Z6576 u44 44),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4392 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z5745,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),Z6850,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z750,Z4531,Z750,Z750⟩,⟨(R u93 Z1595 93),(R (R Z5373 u20 20) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3570,Z7205,Z3570,Z3570⟩⟩,⟨⟨Z1029,Z4704,Z1029,Z1029⟩,⟨Z1948,Z5520,Z1948,Z1948⟩,⟨Z2779,Z6286,Z2779,Z2779⟩,⟨Z3852,(R Z7379 u44 44),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7491,(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z4731,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1960,Z5527,Z1960,Z1960⟩,⟨(R Z2784 u120 120),Z6358,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4227,(R (R Z7680 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1329,(R Z5148 u100 100),Z1329,Z1329⟩,⟨Z2185,Z5638,Z2185,Z2185⟩,⟨(R u124 Z3030 124),Z6594,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z502,Z4414,Z502,Z502⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z5755 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,Z6860,Z3321,Z3321⟩⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5381 u20 20) u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2528 49),Z6040,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R (R Z7228 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4126 u20 20),(R Z7532 u44 44),(R u1 Z36 1)⟩,⟨Z1101,(R Z5076 u20 20),Z1101,Z1101⟩,⟨Z1987,Z5557,Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6452 u24 24) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4260 u20 20),(R Z7714 u44 44),(R u72 Z286 72)⟩,⟨Z1368,Z5176,Z1368,Z1368⟩,⟨Z2224,(R Z5667 u100 100),Z2224,Z2224⟩,⟨(R u124 Z3087 124),Z6692,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4446,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z5796,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,Z6946,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4591 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5431,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3645,Z7248,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4162,Z7618,(R u65 Z69 65)⟩,⟨Z1161,(R Z5105 u100 100),Z1161,Z1161⟩,⟨Z2041,Z5591,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4296 u20 20),Z7757,(R u72 Z329 72)⟩,⟨Z1407,Z5209,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5701,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6773,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4478,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5318 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),Z5841,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,Z7042,Z3463,Z3463⟩⟩,⟨⟨Z930,(R Z4627 u103 103),Z930,Z930⟩,⟨(R (R Z1814 u100 100) u103 103),Z5457,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6200,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3718,Z7310,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R (R Z7655 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u29 Z1267 29),(R Z5128 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2146,(R Z5612 u100 100),Z2146,Z2146⟩,⟨(R u124 Z2985 124),(R Z6544 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R Z7818 u44 44),(R u65 Z434 65)⟩,⟨(R u124 Z1448 124),(R Z5239 u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2321 109),(R Z5726 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z6833,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4514 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5356 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R Z7152 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z979,Z4671,Z979,Z979⟩,⟨(R u109 Z1905 109),Z5498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6258,Z2731,Z2731⟩,⟨Z3774,Z7354,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R (R Z7504 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),Z5059,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1966,Z5533,Z1966,Z1966⟩,⟨(R u56 Z2790 56),Z6408,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z244,Z4232,(R Z7690 u44 44),Z244⟩,⟨Z1343,(R Z5155 u100 100),Z1343,Z1343⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z6608,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4423,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,(R Z6865 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4550,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5395 u20 20) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7232 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4135,(R (R Z7567 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R Z5086 u20 20),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1998,(R Z5564 u103 103),Z1998,Z1998⟩,⟨(R u56 Z2843 56),(R (R Z6460 u24 24) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z290,(R Z4266 u20 20),Z7735,Z290⟩,⟨Z1376,Z5182,Z1376,Z1376⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨(R u124 Z3094 124),(R Z6741 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z556,Z4452,Z556,Z556⟩,⟨(R u29 Z1503 29),(R Z5290 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2396 45),Z5805,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3432,(R (R Z6973 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z900,Z4599,Z900,Z900⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2586 49),Z6156,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3672,Z7255,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4167,(R (R Z7639 u24 24) u88 88),Z88⟩,⟨(R Z1172 u24 24),Z5114,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u72 Z2071 72),Z5597,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2965,Z6496,Z2965,Z2965⟩⟩,⟨⟨(R Z352 u103 103),Z4320,(R Z7776 u44 44),(R Z352 u103 103)⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z5710 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,(R (R Z6819 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨(R u93 Z1535 93),(R Z5329 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2479 80),Z5852,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3488,(R (R Z7083 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨Z2628,Z6220,Z2628,Z2628⟩,⟨Z3733,(R (R Z7333 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4206,(R (R Z7662 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z5618,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2989,Z6556,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1457 124),Z5245,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),Z5732,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3267 64),(R Z6841 u44 44),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4520,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1582 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6002 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,Z7178,Z3540,Z3540⟩⟩,⟨⟨Z988,Z4686,Z988,Z988⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R Z6266 u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3800,Z7362,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R (R Z7508 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),(R Z5063 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1971,Z5537,Z1971,Z1971⟩,⟨Z2801,Z6420,Z2801,Z2801⟩⟩,⟨⟨(R Z269 u8 8),Z4246,Z7697,(R Z269 u8 8)⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨(R Z2211 u44 44),(R Z5655 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3042,Z6620,Z3042,Z3042⟩⟩,⟨⟨Z510,(R Z4430 u100 100),Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z5270 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R Z5774 u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3341,Z6871,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4559 u100 100) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5403 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6070,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,Z7238,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4143,(R (R Z7573 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨Z2003,Z5576,Z2003,Z2003⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z298,(R Z4272 u20 20),Z7742,Z298⟩,⟨Z1383,(R Z5195 u20 20),Z1383,Z1383⟩,⟨Z2239,(R Z5685 u103 103),Z2239,Z2239⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6757 u44 44),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4466,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),Z5297,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z5816,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R (R Z6978 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z920,Z4614,Z920,Z920⟩,⟨Z1782,Z5442,Z1782,Z1782⟩,⟨(R u49 Z2590 49),Z6182,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,Z7267,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R (R Z7644 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z5118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2971,Z6518,Z2971,Z2971⟩⟩,⟨⟨(R u72 Z386 72),Z4334,(R Z7798 u44 44),(R u72 Z386 72)⟩,⟨(R u12 Z1416 12),Z5224,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),(R Z5716 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u128 128),(R (R Z6823 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4495,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5341 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z5879,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3495,Z7089,Z3495,Z3495⟩⟩,⟨⟨(R Z960 u20 20),Z4651,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1828,(R Z5472 u100 100),Z1828,Z1828⟩,⟨(R (R Z2677 u100 100) u120 120),Z6242,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3741,(R (R Z7337 u24 24) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R (R (R Z7669 u24 24) u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z1307,(R Z5138 u100 100),Z1307,Z1307⟩,⟨Z2176,(R Z5626 u103 103),Z2176,Z2176⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z470 12),Z4379,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1470 29),Z5249,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z5738,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3274 64),Z6846,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4527,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5368 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z6016,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,Z7185,Z3564,Z3564⟩⟩,⟨⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨Z2769,Z6278,Z2769,Z2769⟩,⟨Z3842,Z7371,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,Z7513,(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5546 u100 100),Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u120 120),Z6436,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z282,Z4251,Z7706,Z282⟩,⟨Z1357,(R Z5167 u103 103),Z1357,Z1357⟩,⟨Z2217,Z5662,Z2217,Z2217⟩,⟨(R u124 Z3080 124),(R Z6640 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4438 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1495 93),(R Z5276 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z5782 u100 100),Z2382,Z2382⟩,⟨Z3357,(R (R Z6905 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4582 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5411 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6094,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7243,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u100 100),(R Z7590 u44 44),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z5097,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2033 56),Z5587,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2921 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4290 u20 20),(R Z7749 u44 44),(R Z322 u8 8)⟩,⟨Z1394,(R Z5202 u20 20),Z1394,Z1394⟩,⟨(R u124 Z2271 124),Z5693,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6769,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4471,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),Z5305,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),(R Z5826 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3456,(R Z7016 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z924,Z4619,Z924,Z924⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R u113 Z2604 113),Z6191,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R Z7275 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4187,(R (R Z7648 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z1200,Z5122,Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),Z6536,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4347,Z7806,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1441,Z5234,Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z5720,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z6829,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨(R u29 Z1564 29),(R Z5350 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z5966,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R (R (R Z7111 u24 24) u44 44) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z969,Z4666,Z969,Z969⟩,⟨Z1837,(R Z5483 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6250,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3760,Z7343,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4219,(R (R Z7675 u24 24) u88 88),(R u12 Z156 12)⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨(R Z3023 u60 60),Z6578,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z478,Z4394,Z478,Z478⟩,⟨(R u29 Z1475 29),Z5256,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z5746,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6851,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4532,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7206,Z3572,Z3572⟩⟩,⟨⟨Z1030,Z4706,Z1030,Z1030⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨Z2780,Z6288,Z2780,Z2780⟩,⟨Z3854,Z7383,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7501 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z4732,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1961,Z5530,Z1961,Z1961⟩,⟨Z2785,(R (R Z6402 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4228,(R (R Z7682 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1330,(R Z5150 u100 100),Z1330,Z1330⟩,⟨Z2186,Z5641,Z2186,Z2186⟩,⟨(R u124 Z3031 124),Z6596,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z503,Z4415,Z503,Z503⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z5759 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6861,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4546,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1659,(R Z5385 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3594,(R (R Z7229 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4128 u20 20),Z7533,(R u1 Z37 1)⟩,⟨Z1114,(R Z5077 u20 20),Z1114,Z1114⟩,⟨Z1990,Z5558,Z1990,Z1990⟩,⟨(R Z2839 u103 103),(R (R Z6454 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4262 u20 20),Z7718,(R u72 Z287 72)⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨Z2225,(R Z5670 u100 100),Z2225,Z2225⟩,⟨(R u124 Z3088 124),Z6694,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z525,Z4447,Z525,Z525⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨(R u45 Z2393 45),Z5797,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3382,(R (R Z6947 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),Z5432,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2577 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,Z7249,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4163,(R (R Z7635 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1167,Z5108,Z1167,Z1167⟩,⟨(R u56 Z2042 56),Z5592,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R (R Z6484 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z331 72),(R Z4306 u20 20),(R Z7769 u44 44),(R u72 Z331 72)⟩,⟨Z1408,(R Z5212 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5707,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4479,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1532 93),(R Z5322 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2470 80),Z5842,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3464,Z7054,Z3464,Z3464⟩⟩,⟨⟨Z931,(R Z4628 u103 103),Z931,Z931⟩,⟨(R Z1815 u100 100),Z5458,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),Z6202,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3719,Z7311,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4198,(R (R Z7656 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5129,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z5615 u100 100),Z2156,Z2156⟩,⟨(R u124 Z2986 124),Z6548,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R Z7819 u44 44),(R u65 Z440 65)⟩,⟨Z1450,Z5240,Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R Z5727 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z6834,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z696,(R Z4515 u100 100),Z696,Z696⟩,⟨(R u29 Z1569 29),(R Z5357 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R Z7154 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z980,Z4672,Z980,Z980⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6260,Z2734,Z2734⟩,⟨Z3793,Z7356,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R (R (R Z7505 u24 24) u44 44) u88 88),(R u65 Z24 65)⟩,⟨Z1042,Z5060,Z1042,Z1042⟩,⟨Z1967,(R Z5534 u103 103),Z1967,Z1967⟩,⟨(R u56 Z2795 56),Z6412,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z247,Z4234,Z7691,Z247⟩,⟨Z1347,(R Z5156 u100 100),Z1347,Z1347⟩,⟨Z2203,Z5652,Z2203,Z2203⟩,⟨(R u124 Z3035 124),Z6614,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4426,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1488 93),Z5267,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z5768 u100 100),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,(R Z6866 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4551,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6058,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z7233 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4138,(R (R Z7570 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R Z5087 u20 20),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1999,Z5567,Z1999,Z1999⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z6462 u24 24) u88 88),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z291,(R Z4268 u20 20),Z7736,Z291⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨Z2236,Z5678,Z2236,Z2236⟩,⟨(R u124 Z3098 124),Z6754,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u29 Z1504 29),(R Z5291 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),Z5806,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3433,(R (R Z6974 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z906 u20 20),Z4602,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z5437,Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z6170,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3674,Z7257,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R (R Z7640 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1187,Z5115,Z1187,Z1187⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5598 u100 100),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2968 u60 60),Z6500,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4322,(R Z7777 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1412,Z5220,Z1412,Z1412⟩,⟨(R u45 Z2304 45),(R Z5711 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3202,(R (R Z6820 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4490,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2482 u128 128),Z5855,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3489,Z7084,Z3489,Z3489⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨Z1822,(R Z5464 u100 100),Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),Z6224,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3735,(R (R Z7334 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4207,(R (R Z7663 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5620,Z2161,Z2161⟩,⟨Z2990,Z6560,Z2990,Z2990⟩⟩,⟨⟨Z455,Z4371,Z455,Z455⟩,⟨(R Z1460 u76 76),Z5246,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3268 64),Z6842,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z722,(R Z4523 u103 103),Z722,Z722⟩,⟨(R u93 Z1583 93),(R Z5364 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z6004 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3542,Z7179,Z3542,Z3542⟩⟩,⟨⟨Z1017,Z4687,Z1017,Z1017⟩,⟨Z1931,(R Z5511 u100 100),Z1931,Z1931⟩,⟨Z2754,(R Z6267 u44 44),Z2754,Z2754⟩,⟨Z3813,(R Z7363 u44 44),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R (R Z7509 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,Z5540,Z1972,Z1972⟩,⟨Z2807,Z6426,Z2807,Z2807⟩⟩,⟨⟨(R Z270 u8 8),Z4247,(R Z7698 u44 44),(R Z270 u8 8)⟩,⟨Z1354,Z5160,Z1354,Z1354⟩,⟨(R Z2212 u44 44),Z5657,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3043,Z6622,Z3043,Z3043⟩⟩,⟨⟨(R Z511 u76 76),Z4434,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5271 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z5777 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4560 u100 100) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6072,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7239,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R (R Z7576 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5091,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6470 u24 24) u88 88),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z300,(R (R Z4274 u20 20) u100 100),Z7743,Z300⟩,⟨Z1384,(R Z5196 u20 20),Z1384,Z1384⟩,⟨Z2240,(R Z5686 u103 103),Z2240,Z2240⟩,⟨(R (R u124 Z3103 124) u128 128),Z6758,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4467,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),Z5298,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R Z5818 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R (R Z6979 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z921,Z4615,Z921,Z921⟩,⟨Z1783,Z5443,Z1783,Z1783⟩,⟨(R u49 Z2591 49),Z6184,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3688,Z7269,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4183,(R (R (R Z7645 u24 24) u44 44) u88 88),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),(R Z5119 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z5602,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2972 u60 60),Z6522,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4336,(R Z7800 u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u12 Z1419 12),(R Z5227 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),(R Z5717 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u128 128),(R (R Z6824 u24 24) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4496,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5345 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),Z5886,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,Z7091,Z3496,Z3496⟩⟩,⟨⟨Z962,Z4654,Z962,Z962⟩,⟨Z1830,Z5474,Z1830,Z1830⟩,⟨Z2681,Z6244,Z2681,Z2681⟩,⟨Z3756,(R (R Z7338 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,Z4212,(R (R (R Z7670 u24 24) u44 44) u88 88),Z139⟩,⟨Z1311,Z5139,Z1311,Z1311⟩,⟨Z2177,(R Z5627 u103 103),Z2177,Z2177⟩,⟨Z3011,Z6572,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z471 12),Z4386,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1472 29),(R Z5250 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z5741,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6848,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4528,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5371 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6020,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,Z7202,Z3566,Z3566⟩⟩,⟨⟨Z1024,Z4702,Z1024,Z1024⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨Z2777,Z6280,Z2777,Z2777⟩,⟨Z3847,Z7372,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,Z7522,(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R Z5549 u100 100),Z1976,Z1976⟩,⟨(R Z2835 u120 120),Z6440,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z283,Z4252,Z7707,Z283⟩,⟨Z1358,(R Z5170 u103 103),Z1358,Z1358⟩,⟨Z2218,(R Z5663 u100 100),Z2218,Z2218⟩,⟨(R u124 Z3081 124),Z6656,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4439 u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1496 93),(R Z5277 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z5788 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6909,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4583 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5417 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6096,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7244,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u100 100),(R Z7605 u44 44),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z5100,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2035,(R Z5588 u100 100),Z2035,Z2035⟩,⟨(R u113 Z2927 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4292 u20 20),(R Z7750 u44 44),(R Z323 u8 8)⟩,⟨Z1400,(R Z5203 u20 20),Z1400,Z1400⟩,⟨(R u124 Z2274 124),Z5696,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6770,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z568 12),Z4472,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1528 93),Z5306,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2433 u103 103),(R Z5830 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3458,(R Z7017 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z926,Z4620,Z926,Z926⟩,⟨Z1811,Z5453,Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6192,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,Z7278,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R (R Z7652 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1254,Z5125,Z1254,Z1254⟩,⟨Z2133,(R Z5608 u100 100),Z2133,Z2133⟩,⟨Z2978,Z6538,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4350,Z7809,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u124 Z1443 124),Z5235,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z5723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,Z6830,Z3237,Z3237⟩⟩,⟨⟨(R Z692 u16 16),Z4510,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5351 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z5968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z7130 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z970,Z4667,Z970,Z970⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6251,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3763,Z7344,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4223 u103 103),(R (R Z7676 u24 24) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1323,Z5143,Z1323,Z1323⟩,⟨Z2182,Z5633,Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z6580,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z491,Z4402,Z491,Z491⟩,⟨(R u29 Z1476 29),Z5257,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z5752,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z6856 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z756 80),Z4533,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5376 u20 20) u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2524 49),Z6035,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7210,Z3575,Z3575⟩⟩,⟨⟨Z1031,Z4707,Z1031,Z1031⟩,⟨Z1953,(R Z5522 u100 100),Z1953,Z1953⟩,⟨(R Z2781 u120 120),Z6350,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3855,Z7392,Z3855,Z3855⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28146 ok28146)
