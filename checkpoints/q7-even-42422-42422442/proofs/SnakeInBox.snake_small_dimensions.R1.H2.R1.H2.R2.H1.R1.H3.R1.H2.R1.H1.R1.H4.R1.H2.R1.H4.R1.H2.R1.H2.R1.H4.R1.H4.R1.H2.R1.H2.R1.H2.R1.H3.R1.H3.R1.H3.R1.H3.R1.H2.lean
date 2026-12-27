import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711438234930348092) (lf 8781532959386884407304) (lf 57349)) (node (lf 7046897703) (lf 16107462768) (lf 8560181064089500958776) (lf 7046897703)) (node (lf 141300197744817) (lf 123159530176596) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338079) (lf 891797948303196180) (lf 6510338079) (lf 6510338079))) (node (node (lf 13355901063) (lf 3244303) (lf 9445804900524521013262) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 900806791724818462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 8855148809891132719132) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3260743) (lf 7231952421693516349462) (lf 15944596496403)) (node (lf 99517816152213) (lf 918844280247222307) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 8855337974269622157364) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 103914386137229) (lf 3277173) (lf 8560226089090658467876) (lf 103914386137229)) (node (lf 417835) (lf 109961766567966) (lf 417835) (lf 417835)) (node (lf 14430134471) (lf 1130537656016338952) (lf 14430134471) (lf 14430134471)) (node (lf 9445818463007429755056) (lf 6789068426640514777096) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1138823) (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 1138823)) (node (lf 15772000427) (lf 112161125400600) (lf 8560226106682844512324) (lf 15772000427)) (node (lf 1630403) (lf 1008892084880637976) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 792718756635082774) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3522845) (lf 6789149498030877360148) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 878297596391964716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15638012041) (lf 7527046288075924013086) (lf 15638012041) (lf 15638012041)) (node (lf 16577847527) (lf 882802294390292528) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 3391829) (lf 8707800033984021921814) (lf 117110136283269)) (node (lf 65424767508519) (lf 1144026466477916236) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513271052884082760) (lf 9372026958916594040896) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084202605) (lf 1130533262801600592) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4362330141) (lf 3473789) (lf 9076590809066900946982) (lf 4362330141)) (node (lf 2056347) (lf 131952938975276) (lf 2056347) (lf 2056347)) (node (lf 1761481) (lf 1130504670935449612) (lf 1761481) (lf 1761481)) (node (lf 16443547861) (lf 8707538817509052563464) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 17249067201) (lf 6493992581253686394892) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 774708756574732316) (lf 9445777909713082318918) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 954858784151683096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3457327) (lf 8560172037099036901396) (lf 112711552835717)) (node (lf 132504104607917) (lf 810743601377476654) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551661581) (lf 7896125284738862252062) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 1153018270220419099) (lf 16175145189) (lf 16175145189))) (node (node (lf 84023517546408279781031942) (lf 3375457) (lf 9445480653445977653284) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 10469212184) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 138004279394331) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 1153049058358591592) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1400995) (lf 13087506460) (lf 8707691961886615994416) (lf 1400995)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 1130485979371716622) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 9445471630853560107016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 6051207674188580175886) (lf 1543577607)) (node (lf 8707655931444491223180) (lf 1080953531236483100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 1080973869248479256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3473723) (lf 6493992586751244533782) (lf 10671480971)) (node (lf 1482805) (lf 1080962877555081268) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 9371864818334892130348) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 1130538758749208632) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825410071) (lf 3244397) (lf 8781478931584518651940) (lf 3825410071)) (node (lf 35737953558553) (lf 95667980976156) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916693) (lf 1130504670667014152) (lf 14295916693) (lf 14295916693)) (node (lf 132507191877809) (lf 1153059509825962102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811120685952352403462) (lf 13422362659) (lf 8781695110963702595632) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 1130533258372415502) (lf 6510321693) (lf 6510321693)) (node (lf 2007273) (lf 8781442887394336833544) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 90119) (lf 70927023792239) (lf 7674737322161552801800) (lf 90119)) (node (lf 7046832165) (lf 17046683715) (lf 8707800052675719594040) (lf 7046832165)) (node (lf 141300197695665) (lf 131955757547606) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843423) (lf 1044920335634071572) (lf 1843423) (lf 1843423))) (node (node (lf 4899020807) (lf 3277077) (lf 8707538824106122330132) (lf 4899020807)) (node (lf 105015240155303) (lf 918841536971112478) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012103) (lf 7527055294175667142684) (lf 15638012103) (lf 15638012103)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 3424585) (lf 9076626829067826954262) (lf 46731190542357)) (node (lf 134702591025317) (lf 954873083104755784) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159878) (lf 9371900851529957670964) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203907735783) (lf 1044943975603830854) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 990895282651873428) (lf 3228023) (lf 9076734923155465437220) (lf 990895282651873428)) (node (lf 1548459) (lf 123155906297886) (lf 1548459) (lf 1548459)) (node (lf 14967038103) (lf 1153059502443986952) (lf 14967038103) (lf 14967038103)) (node (lf 16577880275) (lf 8559955857719852957704) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204363) (lf 8658083953) (lf 9445777875628221857800) (lf 1204363)) (node (lf 1417261) (lf 116561319460888) (lf 9445669822222513602628) (lf 1417261)) (node (lf 46734412161093) (lf 783713199668314136) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1130511268676403222) (lf 17248821457) (lf 17248821457))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 8707655917696434176020) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 900827139401121836) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 7527082316872943042590) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 936845489918836784) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087049461892) (lf 3539285) (lf 9076861016248450646038) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 1080981569252753494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 8855392028460266979400) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913489) (lf 1130537660848177232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6510092319) (lf 3383707) (lf 9445561719338782097446) (lf 6510092319)) (node (lf 532541) (lf 105564793733166) (lf 532541) (lf 532541)) (node (lf 1843401) (lf 1130512367516958732) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 9445408580458776805384) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 7674584201973245181964) (lf 10000343173)) (node (lf 95119232770189) (lf 878297595318222876) (lf 8781695128555888640080) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 954862082686615576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3473717) (lf 8560181044298291658772) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 954858789453594670) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114947084) (lf 9372026940224896368670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 3514795) (lf 7674638258362913259556) (lf 118208171532423)) (node (lf 135801968320663) (lf 12080021528) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991998988336) (lf 1130534364192292972) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 88255274414894044026257412) (lf 11544059948) (lf 7674728336952530599984) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 792718756098211854) (lf 2056415) (lf 2056415)) (node (lf 17249001717) (lf 7305658325498614562824) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7231862345302922264590) (lf 2617368583)) (node (lf 1433647) (lf 1144000075715338268) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 1080980466318344216) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3375425) (lf 7674584207470803320854) (lf 11745222791)) (node (lf 29140480991253) (lf 954863187500105782) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 7822320302841473335342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 1130512371275055172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759285257) (lf 3162479) (lf 7305793448880598712356) (lf 31337759285257)) (node (lf 3825639449) (lf 109961632350236) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 891787497707888648) (lf 16443416773) (lf 16443416773)) (node (lf 141303419347153) (lf 8559919828922833928200) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1035927981531652258) (lf 13691543628) (lf 8781713125362212110384) (lf 1035927981531652258)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 761933) (lf 1153059502846640142) (lf 761933) (lf 761933)) (node (lf 17248886969) (lf 7305739390291907379208) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 548875) (lf 14093889002893308837950) (lf 9076689871766028861448) (lf 548875)) (node (lf 3825606665) (lf 94568939094040) (lf 9445795916415010439224) (lf 3825606665)) (node (lf 1153027620231151792) (lf 139654083887216) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17114587351) (lf 1071941933398343700) (lf 17114587351) (lf 17114587351))) (node (node (lf 109960357789828) (lf 3408153) (lf 6493992585651732906004) (lf 109960357789828)) (node (lf 131403519221903) (lf 963857187447791646) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 7822284264148849655836) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1098969578946330662) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840616371656237074) (lf 3440973) (lf 8560172038198548529174) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 1080973874818842696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 7896125297933001785398) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203907735727) (lf 1071965573368102982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563215) (lf 3342711) (lf 9076843009546522525732) (lf 2080563215)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 698140415009931276) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 9076464691784659927048) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 70927023743041) (lf 9445804897225986129928) (lf 1597587)) (node (lf 59926672416805) (lf 131952334995480) (lf 9076861041537218084932) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 1008893184392282136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 1044920335768289302) (lf 827459) (lf 827459))) (node (node (lf 9887652997285959254020) (lf 3326247) (lf 7674674278363839266836) (lf 9887652997285959254020)) (node (lf 62126769446959) (lf 954857689941966892) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388921925) (lf 9371765731446508404766) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161895) (lf 1062946279485440048) (lf 7584161895) (lf 7584161895))) (node (node (lf 47830836387863) (lf 3490135) (lf 6789149506826970382372) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 1080987063388209187) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175079633) (lf 9372026963314640552008) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 1153059507275825232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6510092313) (lf 3506559) (lf 8707908129171172032550) (lf 6510092313)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 1130531059214909452) (lf 778315) (lf 778315)) (node (lf 13798732086116386390070) (lf 7231862342004387381256) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11074117765) (lf 1157564758318907584) (lf 8707610877302113878028) (lf 11074117765)) (node (lf 103915728511117) (lf 864776894858919964) (lf 9076861048134287851600) (lf 103915728511117)) (node (lf 15503794375) (lf 1144014369366392856) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3408183) (lf 8560226080294565445652) (lf 1171471)) (node (lf 3691421747) (lf 1080959579020197934) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 7527136367765052981292) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419851410) (lf 3309923) (lf 9002803831672416895012) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 13690830872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 1130485978969063432) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1130538762238869612) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125906229436549) (lf 13087653934) (lf 8707755012281399296048) (lf 125906229436549)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 2105591) (lf 8781397851398063046664) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 8707601871202370748430) (lf 9597689991)) (node (lf 61026184060967) (lf 783715955963707422) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 1144046255204073496) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 3178821) (lf 6494001593950499291158) (lf 1543675923)) (node (lf 64325255864341) (lf 1144014371850010678) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 9371900848231422787630) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218401956012) (lf 1130531062973005892) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 253979) (lf 3342703) (lf 8781532974780047196196) (lf 253979)) (node (lf 12953526455) (lf 123155772080156) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 1130517864806744072) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314353) (lf 6051171642093026263048) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288653861) (lf 14227767363) (lf 9445840948013237714992) (lf 3288653861)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 747682760227078164) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 8781478916191355863048) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 141304358887647) (lf 8781587002582412951560) (lf 1138821)) (node (lf 1400875) (lf 100066497314840) (lf 8707755023276515573828) (lf 1400875)) (node (lf 581699) (lf 819740897712504856) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1153006726691160084) (lf 17114587295) (lf 17114587295))) (node (node (lf 13422895236) (lf 3391773) (lf 7674584206371291693076) (lf 13422895236)) (node (lf 131404458746023) (lf 1080971123556745246) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 8855355975473992138780) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1153012774474874918) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3211601) (lf 8560181045397803286550) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1080976068271767587) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 9371900858127027437632) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1153059506604736582) (lf 17114718383) (lf 17114718383))) (node (node (lf 999903581552459926) (lf 3375485) (lf 9445831934216913190948) (lf 999903581552459926)) (node (lf 1466523) (lf 112161729380396) (lf 1466523) (lf 1466523)) (node (lf 15101255893) (lf 1130494775330652172) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 7231799291609604079624) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 8657838145) (lf 8707529812508821061644) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 139648916504600) (lf 9076734941847163109446) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 918828887084204056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 1071941933532561430) (lf 876611) (lf 876611))) (node (node (lf 95118293049483) (lf 3457325) (lf 9076626827968315326484) (lf 95118293049483)) (node (lf 7583834161) (lf 1080958479508570156) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162629) (lf 7896071241543333707806) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 1098975076504469552) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 8560036937906308562980) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1144037463741677664) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 9372026965513663807564) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 1130534363923857512) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 352291) (lf 548888) (lf 9445831935316424818726) (lf 352291)) (node (lf 12953559213) (lf 100067638165556) (lf 12953559213) (lf 12953559213)) (node (lf 12765570287955020955674) (lf 1130534357749841932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16577880247) (lf 8707601867903835865096) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 130303739076749) (lf 954852741669879836) (lf 9076870070726705397868) (lf 130303739076749)) (node (lf 14430036103) (lf 1080969471201902616) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 1215997189164187654) (lf 3522871) (lf 9076861015148939018260) (lf 1215997189164187654)) (node (lf 12282388627) (lf 900827139937992756) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 7822338316140471222316) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 1130533261190987832) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 3228009) (lf 7305739405685070168100) (lf 1677910037)) (node (lf 35737953558581) (lf 16107044888) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 1130494775062216712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 1153059509289091182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026919682161262724) (lf 12214362166) (lf 8707800048277673082928) (lf 1026919682161262724)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 1130517865209397262) (lf 1810525) (lf 1810525)) (node (lf 2023609) (lf 7231916385199915925512) (lf 2023609) (lf 2023609)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 6789194530728616263694) (lf 10134610055)) (node (lf 61026049777679) (lf 819744752982736926) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101532530700077006856) (lf 7084261378811794538524) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3342661) (lf 9445480645749396258838) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1008911876090257472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 8264961099116549947444) (lf 16040730823) (lf 16040730823)) (node (lf 69826572574827) (lf 1130534361507938372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269899) (lf 3482023) (lf 8560181053094384680996) (lf 1269899)) (node (lf 499755) (lf 95668115193886) (lf 499755) (lf 499755)) (node (lf 12618104422856248672326) (lf 1130533257969762312) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445818464107210014896) (lf 8707502788712033533960) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825606695) (lf 15033172003) (lf 8707746009480191049784) (lf 3825606695)) (node (lf 8657575985) (lf 123158993305676) (lf 8657575985) (lf 8657575985)) (node (lf 14832738461) (lf 828747553519894548) (lf 14832738461) (lf 14832738461)) (node (lf 7852630109) (lf 7305793433487435923464) (lf 7852630109) (lf 7852630109)))))) (node (node (node (node (node (lf 90117) (lf 1711438234393477180) (lf 9002893888271801679880) (lf 90117)) (node (lf 7046750217) (lf 16107044931) (lf 8707755016679445807160) (lf 7046750217)) (node (lf 106115557171377) (lf 131955623329876) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604055) (lf 1130512368053829652) (lf 8523604055) (lf 8523604055))) (node (node (lf 13356032135) (lf 3260687) (lf 6789077440436839301140) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 900806791725080606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399367) (lf 9371657643955939688476) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 3293511) (lf 7305739397988488773654) (lf 29139004465171)) (node (lf 103916265447589) (lf 918844286085726280) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 7822338320538517733428) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 1153029267149291588) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121506572181645) (lf 3309941) (lf 8707800041680603316260) (lf 121506572181645)) (node (lf 11584834534455200006170) (lf 112160789856286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16577650899) (lf 1107970729612066824) (lf 16577650899) (lf 16577650899)) (node (lf 1990771) (lf 7231790284410349322248) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204359) (lf 9445881521099197104318) (lf 8781695088973470040072) (lf 1204359)) (node (lf 11745452171) (lf 112155286855704) (lf 8707800059272789360708) (lf 11745452171)) (node (lf 1663171) (lf 1080949679992307736) (lf 1663171) (lf 1663171)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624254603) (lf 3359007) (lf 7305658332095684329492) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 810742501865848876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 8855211861385427648542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1130511270421233712) (lf 16040911047) (lf 16040911047))) (node (node (lf 810733704834072708) (lf 3424597) (lf 8707908120375079010326) (lf 810733704834072708)) (node (lf 65424767508503) (lf 1144026463994478659) (lf 65424767508503) (lf 65424767508503)) (node (lf 1513271053890756680) (lf 7822338331533634011208) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946257) (lf 1071971070926241872) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6509813789) (lf 3506557) (lf 9445525690541763067942) (lf 6509813789)) (node (lf 9224227824150015983770) (lf 139649520484396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101239497) (lf 882790748511567884) (lf 15101239497) (lf 15101239497)) (node (lf 16443547829) (lf 8781325793804024987656) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 141304358904033) (lf 6789140486433576091660) (lf 4630683653)) (node (lf 97318390292645) (lf 774704902311346204) (lf 9076861042636729712710) (lf 97318390292645)) (node (lf 1630279) (lf 819754091852234776) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130494776941264932) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3375413) (lf 8707745989688981749780) (lf 112711552966797)) (node (lf 105564995961004) (lf 819750800632234030) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 8855355976573503766558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 1153018272033013808) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985488019) (lf 3408225) (lf 6789194542823244169252) (lf 100615985488019)) (node (lf 100617327796375) (lf 10603446296) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 698134917183275016) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 1153059508886437992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466531) (lf 10940039198) (lf 8781478938181588418608) (lf 1466531)) (node (lf 864795044384964764) (lf 117659824472116) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 6125057700878335901710) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 1080949679992627228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 1144024264971190296) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222795) (lf 3506491) (lf 6789140491931134230550) (lf 11745222795)) (node (lf 31339638579237) (lf 1144013272338382900) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629901) (lf 8855446056262632734764) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 1153059505665212472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301641) (lf 3260781) (lf 9002839860469435924516) (lf 31337759301641)) (node (lf 3825655833) (lf 98966515908636) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 882780298318929928) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347177) (lf 5460866824533992112136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100617059360903) (lf 13423108168) (lf 9003056039848619868208) (lf 100617059360903)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1071941932995690510) (lf 6241820749) (lf 6241820749)) (node (lf 16443580601) (lf 9002803816279254106120) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 286727) (lf 69826975227999) (lf 8560181037701221892104) (lf 286727)) (node (lf 3825508361) (lf 17047249022) (lf 8707908139066776682552) (lf 3825508361)) (node (lf 869299194305118384) (lf 139652339056726) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114603743) (lf 1130531059751780372) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899151881) (lf 3162391) (lf 9002686729286012026900) (lf 4899151881)) (node (lf 97318524477583) (lf 954852741804097566) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512009) (lf 7084360458003596869660) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 3457353) (lf 9445561710542689075222) (lf 46732801155093)) (node (lf 134702591025301) (lf 963880277192015939) (lf 134702591025301) (lf 134702591025301)) (node (lf 999913480043151502) (lf 9372026952319524274228) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 990895282651873420) (lf 3252619) (lf 9445669804630327558180) (lf 990895282651873420)) (node (lf 1548443) (lf 131951999451166) (lf 1548443) (lf 1548443)) (node (lf 16577650887) (lf 1130481581190922252) (lf 16577650887) (lf 16577650887)) (node (lf 16577880243) (lf 8707529810309797806088) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 8658083937) (lf 8781713103371979554824) (lf 1335435)) (node (lf 26941055131661) (lf 117653516083224) (lf 8707908145663846449220) (lf 26941055131661)) (node (lf 97926681115943860034904130) (lf 810734797835190296) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 891797948437413910) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3211559) (lf 9445525680646158417940) (lf 1155085)) (node (lf 62125695688749) (lf 918828887084204067) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925323) (lf 7084369466302363254814) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 1130517867491098672) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087519248516) (lf 3359063) (lf 9445795897723312766998) (lf 954862087519248516)) (node (lf 93696104730989123407855654) (lf 1080981565829988419) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 8855401035659521736776) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913457) (lf 1107999867945271376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4362313753) (lf 3408255) (lf 8707745999584586399782) (lf 4362313753)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 123159665344712) (lf 936833944040112140) (lf 123159665344712) (lf 123159665344712)) (node (lf 69826975260759) (lf 6125057697579801018376) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074084997) (lf 17248952513) (lf 8560027917512914272268) (lf 11074084997)) (node (lf 103915728511141) (lf 810737553593761820) (lf 9076843033735778336848) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 963869282075574296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130504672546062372) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453707914) (lf 3506485) (lf 8707754996888236507156) (lf 918828892453707914)) (node (lf 131954281685166) (lf 954870335063883822) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344827939109294114897932) (lf 7527082324569524437036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 891813891691561016) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 3162467) (lf 8560081973902582349860) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 12214255640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279995991730552880) (lf 1099008061853302892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99517413499013) (lf 11543273516) (lf 8560172052492199690288) (lf 99517413499013)) (node (lf 4362592287) (lf 105565330604086) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1130500273023090702) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 7674593206973476683784) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 7305649321597894688782) (lf 4764852231)) (node (lf 26941189349391) (lf 1144021518205829148) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 1144030862041055256) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1153011673150554139) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3408193) (lf 8560027923010472411158) (lf 11745353871)) (node (lf 64324987412517) (lf 954863182198366262) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 8855337970971087274030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 936856485035114564) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825410057) (lf 3211631) (lf 7674728330355460833316) (lf 3825410057)) (node (lf 4362543129) (lf 112160655638556) (lf 4362543129) (lf 4362543129)) (node (lf 14295802005) (lf 891797947497889800) (lf 14295802005) (lf 14295802005)) (node (lf 141303419347121) (lf 8707493781512778776584) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1035923583015338118) (lf 13690830915) (lf 9076861030542101807152) (lf 1035923583015338118)) (node (lf 17114325167) (lf 116561655005256) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 698140415546802196) (lf 6241755165) (lf 6241755165)) (node (lf 2105529) (lf 7674674271766769500168) (lf 2105529) (lf 2105529))))) (node (node (node (node (lf 286739) (lf 14093889002892771967038) (lf 9445624753240890982408) (lf 286739)) (node (lf 7046897713) (lf 95668450738200) (lf 9445840952411284226104) (lf 7046897713)) (node (lf 1153027620231119024) (lf 774704900767711256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 1098963531162615828) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960357789828) (lf 3424537) (lf 6789140490831622602772) (lf 109960357789828)) (node (lf 96218744414351) (lf 1008895937332641822) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 7896071240443822080028) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840616371656237060) (lf 3457357) (lf 8707745990788493377558) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 1144024264971190339) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 9371909859828724056118) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 1130534361642156102) (lf 16175194287) (lf 16175194287))) (node (node (lf 86441664369572064459407374) (lf 3449251) (lf 9445777891021384646692) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 100067101294636) (lf 1564827) (lf 1564827)) (node (lf 135804116164759) (lf 1130485979237498892) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679253) (lf 9445399573259522048008) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 70927023611969) (lf 9445840926023005159432) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 131948912074776) (lf 8560226107782356140102) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 810742494416699416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 1130531059885998102) (lf 876647) (lf 876647))) (node (node (lf 9887797112474035109892) (lf 3375405) (lf 8560117993903508357140) (lf 9887797112474035109892)) (node (lf 4362477613) (lf 963864889196724268) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162635) (lf 7379562407478526738462) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047274569) (lf 1130533260654116912) (lf 7047274569) (lf 7047274569))) (node (node (lf 47832447000599) (lf 3539287) (lf 7231871364596804927524) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 1080987066810892384) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 9371900864724097204300) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186217) (lf 1062977065811017832) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1297089473536032792) (lf 3539327) (lf 9445777892120896274470) (lf 1297089473536032792)) (node (lf 499757) (lf 123156980039726) (lf 499757) (lf 499757)) (node (lf 778267) (lf 1062934733606715404) (lf 778267) (lf 778267)) (node (lf 13798700558169410289718) (lf 7305649318299359805448) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 7674638245168773726220) (lf 13221601413)) (node (lf 130304812916909) (lf 900805692213452828) (lf 9445795929609149972560) (lf 130304812916909)) (node (lf 13490512007) (lf 900825483422728216) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3424567) (lf 8707800032884510294036) (lf 25840603750411)) (node (lf 12282405043) (lf 1144009973803499566) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 7527172396562072010796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044936279022436408) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 3342691) (lf 9076590807967389319204) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879364) (lf 738675560167014408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107217) (lf 1153059509154873452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 810742502000967812) (lf 12080930868) (lf 9002902917461288992816) (lf 810742502000967812)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130511268139532302) (lf 2056395) (lf 2056395)) (node (lf 17249001657) (lf 9002758780282980319240) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 9076536752677232869390) (lf 10134560903)) (node (lf 61026184060943) (lf 878297595452440606) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532530700077023300) (lf 6346391615862070296604) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3195205) (lf 6789149499130388987926) (lf 10134659219)) (node (lf 64324987297813) (lf 900827140743299136) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730827) (lf 9372026949020989390894) (lf 16040730827) (lf 16040730827)) (node (lf 1067481769849749676) (lf 1062957274601717828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286299) (lf 3375473) (lf 9002893903664964468772) (lf 1286299)) (node (lf 12953526453) (lf 131951865233436) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 6124958618387998687240) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825524773) (lf 14362632278) (lf 7305793459875714990136) (lf 3825524773)) (node (lf 4362543153) (lf 139651399532616) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 9002839845076273135624) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 141304358887615) (lf 9002947931467330224136) (lf 1204357)) (node (lf 3154485291) (lf 100060054863896) (lf 9002902928456405270596) (lf 3154485291)) (node (lf 614467) (lf 864776894657298456) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1153059503249293332) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3440925) (lf 8560027921910960783380) (lf 1138699)) (node (lf 131403384938639) (lf 1144003926154002462) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638077641) (lf 8855392004271011168284) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 1153059504457252902) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3244369) (lf 8707754997987748134934) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 1080976071694614604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 9371909865326282195008) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 1044949473161969744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 999903581552459918) (lf 3391869) (lf 6789194543922755797030) (lf 999903581552459918)) (node (lf 2056371) (lf 116559775957036) (lf 2056371) (lf 2056371)) (node (lf 14430150857) (lf 792718755963994124) (lf 14430150857) (lf 14430150857)) (node (lf 13724904574675183108148) (lf 7305586267904576503816) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 70926084087873) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 139646432993304) (lf 9445669823322025230406) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 954857684640038936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 1130534358420930582) (lf 942147) (lf 942147))) (node (node (lf 112710479093899) (lf 3359023) (lf 9445561709443177447444) (lf 112710479093899)) (node (lf 106114751783085) (lf 1080971124496269356) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 8855301933377975222302) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 1130537658700693552) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 8707610890496253411364) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 1144046255204073507) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080987069898653896) (lf 9372026969911710318676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186161) (lf 1130537662458789992) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 417827) (lf 1597464) (lf 7231952435987167510576) (lf 417827)) (node (lf 12953559197) (lf 105565196386356) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 8781388844198808289288) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3227907) (lf 8707908114877520871436) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 954870333855924252) (lf 9076897092324469669996) (lf 130304812884109)) (node (lf 8486466154191170060422) (lf 1144019866924613656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1597603) (lf 1130531060825522212) (lf 1597603) (lf 1597603))) (node (node (lf 1215997190170861574) (lf 3359035) (lf 9445795896623801139220) (lf 1215997190170861574)) (node (lf 16308953267) (lf 954862087988478004) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 7896125292435443646508) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 1071957876786708536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13745439023113) (lf 3309929) (lf 7674674287159932289060) (lf 13745439023113)) (node (lf 3825655861) (lf 17046683672) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509764628) (lf 792718755695558664) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074417) (lf 1130538762775740532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8412526040113556504708) (lf 12886237248) (lf 8781587024572645507120) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 1044920335231418382) (lf 6510321749) (lf 6510321749)) (node (lf 17248985321) (lf 7305703361494888349704) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208351879) (lf 3260685) (lf 8560081961807954444302) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 819741998096760862) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614661) (lf 7379409283991684235292) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3162439) (lf 6789194535126662774806) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 1080969474624847936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027382927) (lf 7822284277342989189172) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574823) (lf 1098986071620747332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286173) (lf 3178869) (lf 8707755005684329529380) (lf 1286173)) (node (lf 516147) (lf 98966650126366) (lf 516147) (lf 516147)) (node (lf 12617996332616565440534) (lf 1071941932593037320) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8892402629997261095088) (lf 5534689829625983565832) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288653833) (lf 15033720928) (lf 9076680890955053170744) (lf 3288653833)) (node (lf 96718788228421268288241712) (lf 131955086458956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (node (lf 7852630077) (lf 7674728314962298044424) (lf 7852630077) (lf 7852630077)))))) (node (node (node (node (node (lf 155653) (lf 1711431637323710524) (lf 9076680864566774104072) (lf 155653)) (node (lf 3825606693) (lf 16107724912) (lf 9445624779629170049080) (lf 3825606693)) (node (lf 141300197728441) (lf 139652204838996) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054815) (lf 936833944576983060) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3293455) (lf 7305586274501646270484) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 918823944785068062) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 7527046286976412385308) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3342663) (lf 7674674279463350894614) (lf 46731190509587)) (node (lf 103916265447573) (lf 918844280247222339) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966907023) (lf 8855355988668131672116) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 1153059506470518852) (lf 16175194347) (lf 16175194347))) (node (node (lf 846763051944411276) (lf 3162487) (lf 8781587017975575740452) (lf 846763051944411276)) (node (lf 1564861) (lf 116558836432926) (lf 1564861) (lf 1564861)) (node (lf 14430134423) (lf 1130538755527983112) (lf 14430134423) (lf 14430134423)) (node (lf 7986913395) (lf 7305577260705321746440) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 9003056017858387312648) (lf 1335431)) (node (lf 15772016811) (lf 112163272884248) (lf 9002947964452679057476) (lf 15772016811)) (node (lf 1728707) (lf 1144000075715018776) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 828747553654112278) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3490079) (lf 9002758786880050085908) (lf 11476787339)) (node (lf 1450033) (lf 819749701120606252) (lf 1450033) (lf 1450033)) (node (lf 1679563) (lf 6715398556030482104350) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 891809493645049904) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848892909928580) (lf 3473749) (lf 9076843001849941131286) (lf 954848892909928580)) (node (lf 65424633258023) (lf 1080980469741125716) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396716473473078755400) (lf 8855355999663247949896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 1130534362313244752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4362330137) (lf 3539325) (lf 8560118003799113007142) (lf 4362330137)) (node (lf 4362575925) (lf 98967723868206) (lf 4362575925) (lf 4362575925)) (node (lf 1843413) (lf 1130511268005314572) (lf 1843413) (lf 1843413)) (node (lf 16443416757) (lf 9002686722688942260232) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 141304358904001) (lf 7231862344203410636812) (lf 4630814725)) (node (lf 97318390292621) (lf 878296495806578716) (lf 9445840960107865620550) (lf 97318390292621)) (node (lf 47833655336967) (lf 864790088797028376) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 792723704772952100) (lf 1876163) (lf 1876163))) (node (node (lf 774704907278172292) (lf 3391797) (lf 9076680871163843870740) (lf 774704907278172292)) (node (lf 1080969475564880044) (lf 864786796906020910) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344237589254090412032012) (lf 9371864810638310735902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1153059505128341552) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532435) (lf 3440993) (lf 7231916400593078714404) (lf 118208171532435)) (node (lf 135801968418967) (lf 11543085080) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 1071986461069115419) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1351717) (lf 10603749406) (lf 9076626843361478115376) (lf 1351717)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 6789149491433807593480) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 6493992582353198022670) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1080971123422527516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 954875276826345496) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3522875) (lf 7231862349700968775702) (lf 96217938911367)) (node (lf 31339638579221) (lf 864791194952532022) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 9372026947921477763116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 891820483057057819) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677893641) (lf 3309933) (lf 9076626836764408348708) (lf 1677893641)) (node (lf 4362543157) (lf 100066027552796) (lf 4362543157) (lf 4362543157)) (node (lf 14832804037) (lf 882790748243132424) (lf 14832804037) (lf 14832804037)) (node (lf 132507057856721) (lf 7231754255613330292744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005875364007) (lf 13422362691) (lf 9076843016143592292400) (lf 127005875364007)) (node (lf 12819292319) (lf 131954281152576) (lf 12819292319) (lf 12819292319)) (node (lf 761941) (lf 1130534357884059662) (lf 761941) (lf 761941)) (node (lf 2007225) (lf 9445525674049088651272) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 155659) (lf 69826975227967) (lf 8707754990291166740488) (lf 155659)) (node (lf 7046897701) (lf 85766403489816) (lf 9445777902016500924472) (lf 7046897701)) (node (lf 9445602264933595545776) (lf 131956428636256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 1062934734143586324) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205143286557491204) (lf 3277079) (lf 9445408587055846572052) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 954849988058832926) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 7379562406379015110684) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 3375437) (lf 7305793441184017317910) (lf 29139004465157)) (node (lf 103915996881045) (lf 1080973869248479267) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074081079438) (lf 8265006136212335362102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192058031) (lf 1062958374113345606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8117414155484147122316) (lf 3277175) (lf 8707908128071660404772) (lf 8117414155484147122316)) (node (lf 2056381) (lf 139648580960286) (lf 2056381) (lf 2056381)) (node (lf 14430036119) (lf 698139315498287116) (lf 14430036119) (lf 14430036119)) (node (lf 16309182643) (lf 8781316786604770230280) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597579) (lf 8658083905) (lf 9076861008551869251592) (lf 1597579)) (node (lf 59926403964941) (lf 117660831105048) (lf 9076843027138708570180) (lf 59926403964941)) (node (lf 97926090784102505085681668) (lf 819741997224149016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1130512368188047382) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3227943) (lf 7231952420594004721684) (lf 24740957888523)) (node (lf 4362477615) (lf 918828892922937388) (lf 4362477615) (lf 4362477615)) (node (lf 1663115) (lf 7527091324072197799966) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 1044931880975925296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3408215) (lf 9445840933719586553878) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1080981571400237142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 8855446071655795523656) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202577) (lf 1130538760359821392) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6509797401) (lf 3441023) (lf 9002893904764476096550) (lf 6509797401)) (node (lf 4094074909) (lf 112161863598126) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 1130517865075179532) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 6493992579054663139336) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 8707601870102859120652) (lf 13221568645)) (node (lf 97318390243469) (lf 810733699330375708) (lf 9445777915210640457808) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 864791188308672536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3522869) (lf 9076689878363098628116) (lf 7527046286980775231620)) (node (lf 131954281685164) (lf 963865988708352046) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082885) (lf 7822230229749414133804) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1130512370469748792) (lf 15906726091) (lf 15906726091))) (node (node (lf 819742003734659206) (lf 3195235) (lf 8707655926492527198244) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 12885426200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 1130484879457419272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279994892218925104) (lf 1130537662727225452) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125906229502117) (lf 13087637548) (lf 9445615768031868780592) (lf 125906229502117)) (node (lf 8523358271) (lf 109963377180726) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 828747553117241358) (lf 1728715) (lf 1728715)) (node (lf 2023669) (lf 8560036922513145774088) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 7674584203072756809742) (lf 4764917767)) (node (lf 61026184060971) (lf 774708756708950046) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120437257) (lf 1008923970718318616) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1153011674963247140) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3522881) (lf 8707601875600417259542) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1008906383028650038) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 9371846805035894243374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152620) (lf 1130517868833275972) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330428896601853558792) (lf 3244399) (lf 8560172045895129923620) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 116558702215196) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443416725) (lf 1130512367248523272) (lf 16443416725) (lf 16443416725)) (node (lf 132507057660081) (lf 9076428662987640897544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1035927981061849222) (lf 13691805772) (lf 9445804919216218685488) (lf 1035927981061849222)) (node (lf 17114325151) (lf 117661166649416) (lf 17114325151) (lf 17114325151)) (node (lf 761885) (lf 738675560972320788) (lf 761885) (lf 761885)) (node (lf 1908921) (lf 8560117987306438590472) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 8560226073697495678984) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 98966985670680) (lf 7674737355146901635140) (lf 7046832137)) (node (lf 1153027620096901296) (lf 783712100156669976) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2089183) (lf 1130537656821645332) (lf 2089183) (lf 2089183))) (node (node (lf 109960357789828) (lf 3490073) (lf 7231862348601457147924) (lf 109960357789828)) (node (lf 131403384971431) (lf 1080953531370700830) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638012101) (lf 7527172387765978988572) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3490125) (lf 9445615753738217619478) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1144024269602144328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 8855337980866691924032) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1130537660177088582) (lf 17114718443) (lf 17114718443))) (node (node (lf 855771350710796430) (lf 3187075) (lf 9076861023945032040484) (lf 855771350710796430)) (node (lf 2056383) (lf 105564659515436) (lf 2056383) (lf 2056383)) (node (lf 135804116066455) (lf 738675560435449868) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679221) (lf 6124994647185017716744) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 8657969249) (lf 6051171644292049518604) (lf 1089541)) (node (lf 59926403915789) (lf 131954482479128) (lf 8707800060372300988486) (lf 59926403915789)) (node (lf 117111747322053) (lf 819749693805658136) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 1062934734277804054) (lf 942183) (lf 942183))) (node (node (lf 9887797121270128132100) (lf 3391789) (lf 8707691946493453205524) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 963877534184423468) (lf 7583703085) (lf 7583703085)) (node (lf 44535388921869) (lf 7527136360068471586846) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047258185) (lf 1071953478740197424) (lf 7047258185) (lf 7047258185))) (node (node (lf 47830836371475) (lf 3359067) (lf 7305658340891777351716) (lf 47830836371475)) (node (lf 101717107957927) (lf 1080987068958376032) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 9371909871923351961676) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 1130533264412213352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 131954482479139) (lf 9076861025044543668262) (lf 303139)) (node (lf 499741) (lf 131953073193006) (lf 499741) (lf 499741)) (node (lf 680011) (lf 1130533258238197772) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 7674584199774221926408) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 9445615748240659480588) (lf 11074183301)) (node (lf 130304007577741) (lf 918820090991370268) (lf 8781713156148537688168) (lf 130304007577741)) (node (lf 127007083520135) (lf 954868679756480536) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925283) (lf 936838892849070116) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3473719) (lf 8707908119275567382548) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 1144021519413788718) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8855337969871575646252) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 1130531062167699512) (lf 7315742797) (lf 7315742797))) (node (node (lf 963870386419851398) (lf 3178857) (lf 9445525689442251440164) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 14362001432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200348022960848916) (lf 1130493675550572552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107185) (lf 1130537662861443182) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1026919682631049378) (lf 12080144436) (lf 9445624775231123537968) (lf 1026919682631049378)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 891797947900542990) (lf 1663131) (lf 1663131)) (node (lf 2023657) (lf 9445480638052814864392) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 9445471634152094990350) (lf 11208302727)) (node (lf 25841409253391) (lf 810737553727979550) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101424440460528091144) (lf 6420178592157042720796) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241445) (lf 828753601303609382) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3227973) (lf 7231871356900223533078) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 963875879145463872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027415695) (lf 7084369478396991160372) (lf 14027415695) (lf 14027415695)) (node (lf 1080994217999302828) (lf 1130533261996294212) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302683) (lf 3408241) (lf 9445615761434799013924) (lf 1302683)) (node (lf 105565532897460) (lf 139648446742556) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 6493893499862860808200) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2617548809) (lf 14362001475) (lf 7674728341350577111096) (lf 2617548809)) (node (lf 70922862534705) (lf 116561923440716) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 792718756500865044) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 9076626821371245559816) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106334) (lf 9076734907762302648328) (lf 1335429)) (node (lf 11745468587) (lf 105564055535640) (lf 9076689904751377694788) (lf 11745468587)) (node (lf 680003) (lf 900805692213133336) (lf 680003) (lf 680003)) (node (lf 8657838161) (lf 738675561106538518) (lf 8657838161) (lf 8657838161))) (node (node (lf 1006739467) (lf 3473693) (lf 9002749779680795328532) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1144001175226966046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399305) (lf 9371900838335818137628) (lf 14027399305) (lf 14027399305)) (node (lf 15638257863) (lf 828759098861748272) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 3293521) (lf 9445624760937472376854) (lf 117108525670533)) (node (lf 1499191) (lf 1080976068271767619) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 8855446067257749012544) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1130531063778312272) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140077751713934) (lf 3416479) (lf 8560081975002093977638) (lf 8191210140077751713934)) (node (lf 1400987) (lf 117659287601196) (lf 1400987) (lf 1400987)) (node (lf 1761493) (lf 1130500272888872972) (lf 1761493) (lf 1761493)) (node (lf 16443662549) (lf 7674521149379438624776) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 17249067249) (lf 7231799293808627335180) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 139651063988248) (lf 8707908146763358076998) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 810743593928343576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1130537656955863062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3408175) (lf 7305793440084505690132) (lf 95118293049477)) (node (lf 132503030849709) (lf 1144008874291871788) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 9371810767442782191646) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 1107982275759226928) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 8781397866791225835556) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 1144046257687216240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1108013062084804712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351843) (lf 10940022812) (lf 7305739412282139934768) (lf 1351843)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 1153006726154289164) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 9002749773083725561864) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3293443) (lf 9076861010750892507148) (lf 1105927)) (node (lf 6936768500368374268044) (lf 963856087936163868) (lf 9445831973799331790956) (lf 6936768500368374268044)) (node (lf 1646665) (lf 954873077803057176) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448981879698046982) (lf 3391803) (lf 9445804903823055896596) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 954870335466537012) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 8265060173910305767468) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1130534360702631992) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759301653) (lf 3178861) (lf 8560118002699601379364) (lf 31337759301653)) (node (lf 31339772813337) (lf 86871887822876) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295916741) (lf 1130500272620437512) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363537) (lf 1153055655428358260) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1368103) (lf 12885450816) (lf 9445669811227397324848) (lf 1368103)) (node (lf 12953575599) (lf 112163071557696) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 1130531059349127182) (lf 6510321741) (lf 6510321741)) (node (lf 2105589) (lf 8560081958509419560968) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 9445525677347623534606) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 864780749256523806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512069) (lf 7526983236581629083676) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 9076590800270807924758) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1144019869408149568) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845521) (lf 8265006135112823734324) (lf 16040845521) (lf 16040845521)) (node (lf 69826572574767) (lf 1130537660042870852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1946329101) (lf 3195253) (lf 9076689887159191650340) (lf 1946329101)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 12618104422856248672278) (lf 1130534357481406472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107209818288) (lf 6051198663690790535176) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7046832167) (lf 15033172035) (lf 9445615772429915291704) (lf 7046832167)) (node (lf 106115691389105) (lf 139651667968076) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 882790749048438804) (lf 6510338135) (lf 6510338135)) (node (lf 1711438234930479196) (lf 8560172030501967134728) (lf 1711438234930479196) (lf 1711438234930479196)))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 9445615746041636225032) (lf 286725)) (node (lf 3288637449) (lf 17046986878) (lf 8560226100085774745656) (lf 3288637449)) (node (lf 141300197728433) (lf 123159664394326) (lf 141300197728433) (lf 141300197728433)) (node (lf 8523603999) (lf 1130517865612050452) (lf 8523603999) (lf 8523603999))) (node (node (lf 1122313) (lf 3326223) (lf 7674521155976508391444) (lf 1122313)) (node (lf 131403519221931) (lf 918821190502998046) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 8855211860285916020764) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 3408201) (lf 8781478923887937257494) (lf 29139004497941)) (node (lf 101716973625493) (lf 918844288233209928) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 9371864822732938641460) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 1130517868967493702) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 990878240020267148) (lf 3211639) (lf 9002947946860493013028) (lf 990878240020267148)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 14967038151) (lf 1153006725885853704) (lf 14967038151) (lf 14967038151)) (node (lf 16443662547) (lf 7674512142180183867400) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597575) (lf 2105473) (lf 9076842994153359736840) (lf 1597575)) (node (lf 8633859947400709554314) (lf 116559171977240) (lf 9076734940747651481668) (lf 8633859947400709554314)) (node (lf 1613893) (lf 774706000279355416) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 1130504671606538262) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624270987) (lf 3277089) (lf 6789194534027151147028) (lf 13624270987)) (node (lf 3288719405) (lf 878307491996762156) (lf 3288719405) (lf 3288719405)) (node (lf 15772262603) (lf 7084360459103108497438) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 1130512369932877872) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087519248530) (lf 3490133) (lf 9445777883324803252246) (lf 954862087519248530)) (node (lf 65424633159703) (lf 1008923970718318659) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9371864833728054919240) (lf 14027432137) (lf 14027432137)) (node (lf 70926084202601) (lf 1098992668690514000) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6509813785) (lf 3359103) (lf 8707691956389057855526) (lf 6509813785)) (node (lf 4362575917) (lf 100067235512366) (lf 4362575917) (lf 4362575917)) (node (lf 1745097) (lf 891797947766325260) (lf 1745097) (lf 1745097)) (node (lf 1103514964915290292) (lf 9076473698983914684424) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 130304007577771) (lf 783715955829489692) (lf 8707908152260916215888) (lf 130304007577771)) (node (lf 12027664485213765386246) (lf 900818886352863256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 1130500274499485732) (lf 1876131) (lf 1876131))) (node (node (lf 918820095354028164) (lf 3424565) (lf 7674737328758622568468) (lf 918820095354028164)) (node (lf 131953275027628) (lf 878307492130979886) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827885064449117683724) (lf 8265105202209998159902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 882806692436803640) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 3490145) (lf 7305703376888051138596) (lf 100615985488007)) (node (lf 105015642742935) (lf 11677319192) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991999184944) (lf 1071986464089030764) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3557138469) (lf 13087522846) (lf 9445561724836340236336) (lf 3557138469)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 7231871349203642138632) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 6789140487533087719438) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 1144003926019784732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 1144026463994478616) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3350935) (lf 7305649325995941199894) (lf 10671480967)) (node (lf 64325255864371) (lf 864791188510081078) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 7896026214343152943150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 891820488761327684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410069) (lf 3342701) (lf 9445561718239270469668) (lf 3825410069)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803989) (lf 1130511267736879112) (lf 14832803989) (lf 14832803989)) (node (lf 132507057856689) (lf 7674476113383164837896) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 819750800901554310) (lf 13423370312) (lf 9445777897618454413360) (lf 819750800901554310)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1130537656418992142) (lf 6241820701) (lf 6241820701)) (node (lf 2105577) (lf 7231952413996934955016) (lf 2105577) (lf 2105577))))) (node (node (node (node (lf 286731) (lf 14093889002893308969022) (lf 9002902895471056437256) (lf 286731)) (node (lf 7046733833) (lf 86865915133976) (lf 9076861034940148318264) (lf 7046733833)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 1130533258775068692) (lf 1827031) (lf 1827031))) (node (node (lf 9195012228) (lf 3326231) (lf 6125057704176870785044) (lf 9195012228)) (node (lf 131404458762415) (lf 954870333990141982) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399365) (lf 7527136358968959959068) (lf 14027399365) (lf 14027399365)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 3391821) (lf 7674728322658879438870) (lf 46732801187861)) (node (lf 134702322458773) (lf 1080973869248479299) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 7896107283534492270646) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114734831) (lf 1130533262130511942) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 3309943) (lf 8781695104366632828964) (lf 1302559)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 16577650839) (lf 1130484879725854732) (lf 16577650839) (lf 16577650839)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 70927023743073) (lf 9445795890026731372552) (lf 1335443)) (node (lf 26941055082509) (lf 123156241842200) (lf 9445777908613570691140) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 900806791724777496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1130517865746268182) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3309863) (lf 7305739396888977145876) (lf 42334217805837)) (node (lf 7583703087) (lf 918841537910636588) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 8855256897381701435422) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 3424599) (lf 6494001601647080685604) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 1144031961552699459) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 9371954905720602493000) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202545) (lf 1153035864219058256) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6510092317) (lf 3473791) (lf 9445615762534310641702) (lf 6510092317)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 761883) (lf 1044920335097200652) (lf 761883) (lf 761883)) (node (lf 13798732086116386390102) (lf 6789140484234552836104) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 10000375941) (lf 141303419248833) (lf 9445471633052583362572) (lf 10000375941)) (node (lf 130304007577765) (lf 819740898585133084) (lf 8781713142954398154832) (lf 130304007577765)) (node (lf 14430052551) (lf 900819985864507416) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 1130511269615927332) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707908) (lf 3359031) (lf 9445624759837960749076) (lf 918828892453707908)) (node (lf 1466419) (lf 1008901984982138926) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 8855247897879028072492) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 936849887965347896) (lf 16040943787) (lf 16040943787))) (node (node (lf 963857191810515078) (lf 3228003) (lf 8781442902787499622436) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 13422362648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 698140414741495816) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1108015261108060268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125905692565637) (lf 11678277678) (lf 8560181059691454447664) (lf 125905692565637)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130504671069667342) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 8707610875103090622472) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 8560027918612425900046) (lf 4765048839)) (node (lf 26941189316623) (lf 878296495940796446) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 1144031961552699416) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1153059504323035172) (lf 15906709733) (lf 15906709733))) (node (node (lf 1204243) (lf 3547567) (lf 9445471638550141501462) (lf 1204243)) (node (lf 64325255864357) (lf 1080963977066709046) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 8855355985369596788782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 1044942876092203076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 237595) (lf 3285391) (lf 8707745998485074772004) (lf 237595)) (node (lf 12416639157) (lf 117658213859356) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 936833943771676680) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314385) (lf 5460875831733246869512) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8486322024707295297670) (lf 14228414548) (lf 9445831940813982957616) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 123158724870216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 1130493676355878932) (lf 15101305045) (lf 15101305045)) (node (lf 1153056760913526968) (lf 8707691939896383438856) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1106053) (lf 141304358953199) (lf 8707800026287440527368) (lf 1106053)) (node (lf 7046897673) (lf 98960543219736) (lf 8560181070686570725444) (lf 7046897673)) (node (lf 565315) (lf 810733698323546136) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1107970730417373204) (lf 1826975) (lf 1826975))) (node (node (lf 13422895238) (lf 3375389) (lf 7305649324896429572116) (lf 13422895238)) (node (lf 131403384971407) (lf 1080950779504255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 13490495625) (lf 7822338307344378200092) (lf 13490495625) (lf 13490495625)) (node (lf 6912794663) (lf 1153012772662198299) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3178833) (lf 7674737329858134196246) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 954875276826345507) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 1130538759688732742) (lf 17114718439) (lf 17114718439))) (node (node (lf 999886538786652302) (lf 3219847) (lf 9445795905419894161444) (lf 999886538786652302)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 6789077433839769534472) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 872488965) (lf 8657969217) (lf 6051198665889813790732) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 139646432731160) (lf 9002947965552190685254) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 900814488306286616) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 1130533258909286422) (lf 843811) (lf 843811))) (node (node (lf 9887797121271134789636) (lf 3440941) (lf 9002839851673342902292) (lf 9887797121271134789636)) (node (lf 62126769446957) (lf 1008900885470511148) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551710789) (lf 7822284265248361283614) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 1130534360165761072) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447049751) (lf 3391835) (lf 7674593222366639472676) (lf 47832447049751)) (node (lf 101717107957911) (lf 1144037461594194016) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 8855446073854818779212) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 1071984265065775208) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 1335320) (lf 9445804913718660546598) (lf 319523)) (node (lf 12953559221) (lf 139649654702126) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 1071941932861472780) (lf 679963) (lf 679963)) (node (lf 16577880279) (lf 8560027915313891016712) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 7674737324360576057356) (lf 13221666949)) (node (lf 103915460010125) (lf 918841536836894748) (lf 9076861061328427384936) (lf 103915460010125)) (node (lf 15503909063) (lf 1008911876090232856) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 1130517866685792292) (lf 1990851) (lf 1990851))) (node (node (lf 1215988393071165446) (lf 3506487) (lf 9076843000750429503508) (lf 1215988393071165446)) (node (lf 16308936883) (lf 819754099167117364) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 9371846803936382615596) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 1062950677531951160) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026205551422750854) (lf 3211625) (lf 7231952429390097743908) (lf 7896026205551422750854)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879316) (lf 747682759421771784) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363561) (lf 1130538762373087342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1026915284114751620) (lf 12215148598) (lf 8560226095687728234544) (lf 1026915284114751620)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956932425629850) (lf 1130512367651176462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577798329) (lf 6789194527430081380360) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 9445480641351349747726) (lf 13355786375)) (node (lf 61026049810447) (lf 810734798842003486) (lf 61026049810447) (lf 61026049810447)) (node (lf 12101532526851584983048) (lf 6715326497336932417564) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3293509) (lf 7674593214670058078230) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1008911880586788928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966988999) (lf 7527091336166825705524) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 1071964473856475204) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3457393) (lf 7674737337554715590692) (lf 1269907)) (node (lf 499763) (lf 94568603549726) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 1062934733338279944) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014928) (lf 8559928836122088685576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7046750245) (lf 14362894422) (lf 8560172056890246201400) (lf 7046750245)) (node (lf 8657575993) (lf 117661435084876) (lf 8657575993) (lf 8657575993)) (node (lf 14832803997) (lf 1130500273425743892) (lf 14832803997) (lf 14832803997)) (node (lf 8658002029) (lf 9445561702846107680776) (lf 8658002029) (lf 8658002029))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106302) (lf 9445669789237164769288) (lf 1597573)) (node (lf 11611234443) (lf 109962102112280) (lf 9445624786226239815748) (lf 11611234443)) (node (lf 1614019) (lf 954848888546885656) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695248) (lf 1130493676490096662) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9597722763) (lf 3490077) (lf 9445471637450629873684) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 783720904101576748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 7084324430306089467934) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1130504673351368752) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 3375445) (lf 8560226081394077073430) (lf 117110136348821)) (node (lf 31339772698647) (lf 1080976073842098252) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513262256791060552) (lf 9371954901322555981888) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856946281) (lf 1062963871671484496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080612377) (lf 3441021) (lf 9002803832771928522790) (lf 2080612377)) (node (lf 2056363) (lf 123156845821996) (lf 2056363) (lf 2056363)) (node (lf 1843415) (lf 828747552983023628) (lf 1843415) (lf 1843415)) (node (lf 16443662517) (lf 8559964864919107715080) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 17249067233) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 711654507528044572) (lf 9076843028238220197958) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 819750793317302296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1153059503383511062) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3440943) (lf 7674728321559367811092) (lf 112710479093893)) (node (lf 132504104607919) (lf 1144021519279570988) (lf 132504104607919) (lf 132504104607919)) (node (lf 59929625468997) (lf 8855337962174994251806) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257865) (lf 1130538758212337712) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 9002758795676143108132) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 1144046259834699888) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 138002668584987) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 1130538761970434152) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1368227) (lf 10469531676) (lf 8560118009296671146032) (lf 1368227)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 1153059502712422412) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 9076536749378697986056) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9445795892225754628108) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 1008895937198424092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 963880277192015896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3440955) (lf 6125057705276382412822) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 1008905283517022260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 8855355984270085161004) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1130537659237564472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677910025) (lf 3195245) (lf 8707691955289546227748) (lf 1677910025)) (node (lf 4362543159) (lf 94568469331996) (lf 4362543159) (lf 4362543159)) (node (lf 16443416787) (lf 828747552714588168) (lf 16443416787) (lf 16443416787)) (node (lf 141303419363505) (lf 1153059509691744372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3691372583) (lf 13087801408) (lf 8707908134668730171440) (lf 3691372583)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 794717) (lf 1062934733740933134) (lf 794717) (lf 794717)) (node (lf 17248985273) (lf 8707655911099364409352) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 9076861011850404134926) (lf 11208417415)) (node (lf 91277957880799342247591950) (lf 864777994370547742) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 7895918118056491204636) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3227975) (lf 9445525681745670045718) (lf 1220629)) (node (lf 101716973740181) (lf 1144021520621748288) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730767) (lf 7527172400960118521908) (lf 16040730767) (lf 16040730767)) (node (lf 110621361578709332567834670) (lf 1107993270875504708) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85837127663780156267462668) (lf 3228021) (lf 9445624768634053771300) (lf 85837127663780156267462668)) (node (lf 516123) (lf 105563719991326) (lf 516123) (lf 516123)) (node (lf 12618104419007622332438) (lf 1098963530357309448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445818464106941382832) (lf 6493920521460625080328) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3825524745) (lf 15033983072) (lf 7674737348549831868472) (lf 3825524745)) (node (lf 141300197744825) (lf 117661971955796) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523620447) (lf 1130511268542185492) (lf 8523620447) (lf 8523620447)) (node (lf 1711438234930479164) (lf 8707745983091911983112) (lf 1711438234930479164) (lf 1711438234930479164)))))))
set_option maxRecDepth 524288 in
private def p38516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ef29e3c59521d14f1611283a2a66f4cdc47953c38fda456a9dec05727794f0634f92dea77f1f9c3f0918b0fee461a9dec495087d4eee14692d8a773125c04c53b787da18640cc53b5802e009c33e8569087d09462b58124848b094412283a2a7674aa447e456d802e008c2b6830b02514ec64818855a7621ae22c4c85511e116162c485850bad4ec649f895aa75f4c5c4aa53258842120499253ad801a035a9d5c41700da11842bb93a9a7464e9409e53a78cfa15a49935273883e49ca9d2d39312014e8e349857708950d4e353807708b50d461a8838f06a54e8602391da8277019c0c8813aa73f054c00d8090a73b262c440539b8cae192c9ccc58d08b54e5e00d801702994e5600b814ea72725bc44653918942026218dc7bd0f7e054218bc31b070e0c5a953c083254d4e3e298938d8c1218aa9c5c63d0f5e25344cb8986a7131854387881ca5630fac9584155808e023c01080c882a305540118150a5bb1efc96e53878d12198c3c286b912aa26544c287b0a70b06f402881d2989b0da41ad836518994e0e252850a8deb00a405d92768de31bd432086f0a7031274315537f934222e64bc88b883b71a040ed537d8ac6175a9bdc6cb0e354de604f80c483370e2c1c2860d03354dde0708032a6eb1bdc28449758db225d29b9c3e306954dc6079814ea6df18fc320871aa6db1724285526fa4de0a024d3c679134d4dae42a8954a6d303cc0945367813e03b29afc60f0bad476e04f80c8a3af47648ed871f23ad4c7e1c1931f13314a360ba928d0bad045e08b935ea6cb16ec2df8508936726cc472c38311de23929b1c32d26c326b4469c99311a54d7e2fb8188a5670fa4959418b82e6062a40dc81b26bb0f7438d535b813e031a9acc17902e6031a2a1c5430f1d4d5e4cb897ca6ab140c2eb53538382087c019535196862d040d18b56a69f0f74205485590aa23ec9a4534d804a19729a5c69726931064224498192de26029a3c2d307454d1602b8124a68706fc352865ca68303ec2c2854ca67f05f40b28b40a67b1824285533b8d4a01d40f5533990aa23ec2245337932e21ba48ec93f12394cd698b8916a66711c42328d6ca663087414e532f9dbe0bb470a532d8aa64cae4cf89239326248a994c71901da142a993c41f092e4c96026843ea6472f945b981a117154c8632e87f30f12175a98fc9a911b54c761e483faa6370ea43ff5319882e10ba98bc99511f530a60d18c28991b170c2ea84e698f7323463d81a518394c560398090a62705940af816b21054c465a181a116994c3e038930d80ee142a985cb55169604dc5a1530980f64c02983d3051a9e05646a5530582ca057c6f55303875e1ffa980c0830a154bee3f992faa5ff105c332846b085d4bf625284e6a5f71e1c2eb52f981e60492067c61907da208a065c0cb0032033a97bc5f5086a139a68fc7f10c221f1441045ad87661b74401419982ea0662265c60b1a3d131e26385ad09954bd62f486d712e9347e3f888471a3b0f84411412b8256347c4148d1c825720dc4168d3c824f049c00d812a882b06f4025867f06120762209c415070a104a04cc099002e025a979c073012d216602b843a90af005442c8856a5e3028c26880c8a5df1fc43da88210b8a1e3a976d26712814a5e15d92969127264c44952eb87d64b3a974c67308714b9e33a86c4a5cb06fc0f552df837e4b7a961c42125854b8e14592e1837e1aac0f552df867a07b296ec3e725394b6e2c5845aa5b306fc34f81ea8527029414980eca5af1084242869d08b54b56169834ca5a7015c09452d181e6054a967c7f110494b360df81e6a597107c0de805900654b262a085d69bcb19e426f8438930717d42eb4969932a25a242fc85f130513de27884f70b22175a6f1cde51bc6175a963c68100b210f2962c93f11ed4b0e2c6848308b522a607a83a290c7218c45440a982f202a2960c289050a0e8a95fc5f1094a14a427352bd89f613e415052bb8d5207b20f7c1bf03dd4ae6079814c913f17cc44f52b781d60a8295ac11d022e00ca959c61702ea03ac0cd52a382e64a8a958c7f10c2a1c6441152af837e1aac0f752ad8be214cc27352ab91ea21e64c58878a54305cc950488992de22224b0c98b12c123362f884e690d721ac46652a9932e23ca953c6ab03d924c64b0898b11e924ae4d4892a916b267445a492f929224c2432c865125d4a96498894911ad4a8e2fc92a18776062a930c5f924c14a7e46389931135498e31e926311e14a763f8881ea53723cc4cb8956934f1b2c376497392e61d224bbc8c71326267a4b9c9a7135225ca433c86712ed4a061d89280a533499c4cc52978772102a94ac0bf03154a4e0e081c3074522664ce8898a52349ec1fd528f81ca066a946c0fb033123164ce88c4a517108c21285d6a51314fc2ab52878a7e15f2942c0c103960992941c6d904794a062f686d9100549fe169927d843a0ef41d1527b933623aa93ccb4f03562da293bc18b030e0efc09452758bda2002939c67d087d49c64d983fb11db21ac476494b90aa252c31e526f902649b64d788c192f2230245dc9a9117549ae0798032a4d305d40cd49758e92200c4ba899b933a266a451c9a9114522964a488a4a4cf26a44d35265876e102a931c995129549860b980c3113f0f040c5486990d2227a0c4c1730311497e368839d0bad) (ReplayFast.packedGroup 6 0x4ee7da815f002645dc34584191f6a11a41828575089624044b7888d11f626544368203226e15b403d906d011a001409d456d802645dc34584191f6a11a41828575089624044b7888d11fe262c4408203226e06fc51b91490ada000c002813d063a079c134828b01b241b23d7cfb5007205942b6d17700261a2c20c8fb508d20c142ba93cb08950c160098fb522ee11a41019137037e085c8ad8a3722920c1419e807f03ce312c47f898b110228dc8a480131f6a080c89b807f037e085c8ad833d03ce0a2c836826902a2063c06d43059f6a43a40af801321d24f8c84c8fb5042e456c516856d230e198c011917708d21a2c20c8203226e28dc8a48e571caa4f6c2b592d305fe0c149608c5f282246249d185770f0a240c49f87eb0b52256c4c7918b18da1ae441787aea82306fc19f86a903d1317e62f857719494f6e7da801321d245dc23486af22d6128c01e8c5f27b615dc8c44a2da1d23ed40af8a2ca7f3185c9f3c4a50a1131460df81ed03d60cd49604a2d9f6a004c10b915b27c642648bb841908d2080c89b895f23124e8c480896f111a15dc0df86af1caa28b462f84a30ad6015c62881eb03ce18fc18e8441027a03bc01981250deb17e437a4c5180263ed41019137146e31448a453e39f6a45dc01c815b27c64f6c8c453e380263ed40ad84690aee4fe29edc0131f6a11a41019137037e085c8ad8a3722920cfc35481e918964f2e47d899510da02324afc1bf12bd4f1e39393c38fd6462a490c99d12414df697d85d701f615322b7c56f26f931461458c50a73319dc375538b8aa2460620b8430994b1f648c44c51851a1432625c28d27b53126345934892fb06fc4be40e381c600ca51bcfb5042a004a4c8c063132206fc89b499180c6018489b90e912fb0cf495340a38146175a4afc6a92795253636586ea8d8f1c649754013a3021fb4009459581024e622b0c5610bad141628285d6889b1084040859508b511263fb918a812f064413c8ca48027456c0099137012e460434e844908ba1084226807708b64f1c2ba92db23121a543f091870f0a1ecc4c3899712fa506c9fd916b21320bc4a0c444d9f6a004ca0891368027025c8c0869d08921174210808308b6456c9cc87e70fc21674874918700263ed4a0d93fb22d6426418b82f102ba15446244013a302025c04192db23124e648748323230e1e1434e844908ba108422d85810c1e15d40df93e700c21b1c8c2868f0f66004c4c8916b11ce4ef444793e2802746148c391890f0a460420b866b089a004c33791828d8f460404b8083277608448a4444da30e19ac20b91890f0a462c8c080970d3a108472b9185103a1a3c4048c51146e4e2c363865d05b61e3a009c68f0d921ecc4c38991132e239c4a6888f0c7a004c09e4097a302025c9e1443f8eb61b1204bc097087e3ed403a913700e643a418f91770d2e017420c91810faa1f848c491870aee1e143d9844d131910fe04b8017004e45dc224845d2302118c8b587ed0faa1f8433993bd087e456c8c4918721320c5c2ce816905e207fc62591370aee01fc8744511932e257a04bd1810fda025a144c4a50bad025e8bb91810faa1f9c3f08289012e3ed2286c50d0b8e1442a0ed16b2837013404a54198cd615443cd40978892117404b481f831e053a144d18722b611248c0846322d64ef484c831705e208448a481ff226e462c8c491811cae4eec96c91850512202440f8bc8889b25bc480844ca82f036443ec99510f925b64c5896ca82b08cc33484c127c94ef633993bca827182c31554038322036a9dec56b2779236e4d488db070511268c0844928061fb4041913700ee3ed4a08c1ff22b5503e19393d2a81b0f844228410a807460422487ed2805502e0618124a8134fc49df53f980724fe40465403a81201cc03a913722b643a418f84a10faa500aa04d1771f6a456ca04807f03fe44daa04d15b0832017487487d50fc246248c386930aee0c8c9d1878527a5501e33786cb0e9e1bbaa00c62d26914fe643988e7120a111e20c8446a75315dc19193a8a75b4eb409c444988923ed48c094010fda4e649fc5405837e4a9a9fcd15b091a4fe4874540386a20584627540188923ed48c087ed094245dc8ad84190faa1f848c491870f0a025401a804d009245ac84c866b05e21544218885f0f354ffe024808ea7fb0ee412e53f9a7f2057484c93fb8092024a9fcc09500921f849fbd09922b6461c18b82f1188d4fd620f843ea7e74d249f8c0d927df4e7447f53cf8bee061a445c8f3132e01bc9e74631932a222a317c6310c5e18b42bb93a306464f4e48193d30f654fb61348700a7d70c1417f83a2a7d3129428753c786420c7c9e39188a7cf058c9cc90e8a7cb1b2436f52638d92498a9f1d09901e204f29ccc69d084212249cc53e185164b629efc64d0c9e00ca270c4e109aa175a9eec58f02a54b6e210869b09124b6a9edd185277f1a449a44449a3024efc22493c2a7b311fc36244498faa462433781ff042244dc8a481bf0d3e07b40f58767063a0a2c362906d00be4eec8c2868f09121f9c3f091772316461c20c844910121e1448193d30f614f5e4738990a7ab265c4a6863ca7a724fc4c748f7837e07b242fc85f11ed26164ca8984a77f4efc8c153d1a66e02329e7c8fd26954f3636586eea7970cfc0f653c9882e00f421853bd883e)) (q (ReplayFast.packedGroup 6 0x10ca0c9c171032507860db81e08897106422548ef87d24a3a46cc8ef11b1228647788a0924f25244a349159292249a473c949122922564a4889490c3239c430488791ce221a439c8e710e5217649f885c920724fc4814885927e2212489c9791225242e4bc890a9213264c48448c79326231a46fc99d11bd216e4ce885a921f267448748e193522382467c9a9119d24ee4b7898c914f25bc453491b9316246a43bc99710ed214e4ca88528c7b254c31e493992a218f249bc94f0c7916e649c85b8926b24ec2dc48e1926a16e246fc9370b710e0e46f838291bb23841c1485b91ba0e0a00ac85b0029214e429801490bb217400a486190c20052953c6510dd94a5e0b993cea4ff01ac9df527581024e6a0edc1bd03b546260df933a8a871fcc2a15187884a4d028c2c7f1271101be037934a90b3107c42c518387ba4a5a68ec7f11a39379620f8de4a2ef107c974515b80fe4b7a8a4c081258544de34f92e6852701ec149489f82e6227a07ec17701f91e3e3f9878e844f0704113481d8fe22072410c7f11041208e3f8882283d306fc0f4418582e606120c3c173030d06360b9818c83b306f40ec41d5837a07520ebc1bd03ad10ee20f843a8883107c22046d18fea1b4222dc42108b50b7e0e182de8a9b10942a641d3837a074a0cbc175032d06760ba819c832b05d40ca5099876a49d221ec41f087910e620f8438989701fc62546c78c2a1b1a226c6a7089941b603f93c0a09301ec9f04d1f87ce347a067c7f1019d395e04192ae9cab107c963498f80d601bc831413d89b610f209dc39707220d32009c0130276263c2d092f28027395c8bb813d00de44dc09d898f00e601ac83680131caa023c00d8049008e054c84c9049067a456c109816702fa45240f586a526ca061c5a0516b811e006c0a750e990fa23c272bce57013204ea72bc48b0275099e1b882ca83d701d40df828b03d50986130838904cd32962df850e984b1c4c3bd498f8276263c09d90e900da238c8bb488d911a25bc441493d8e3e1ae214cc5b907060a6449e4a2d813a03624c8c0290189263e09e88e3891602621a9c48b0842162c1a948b18b7616fc285413d827604f4218c45d013104f647188b1002645dc34584190276263c84c813d21d228dc8b580430fca10c48c3498f91c604ec0248e57027b238c09e8c2522ed23ee1f1927e91c704f4516915a827b004c8bb813b226e01d44c7813c85332524471413da26e04f447d41ed80ea06fc99d86a5052a0a640f648fb8276264484c413da26e004c8bb868b027a23ec481893f12b644dc00988b10d724f0c0df813b00261d043939149230a0a3499d48fb827611248c48075002645dc345841908964e8c2ba90e9067a23ea09ec13d02ce456a458c13b0026198c3329187274e45aa224c07512bd10be47388b0827b04f48bb813b194a004c230916b0ad64c9c33c9183274e461c217915b0fd61122217c013194a1174217813b231701244124fb5895213aa0f6c1ed066a0e8a652c13b0092329489b8a2d22b6309472bd0e900e603cc98a85a10b4e4b441b78128910323fc4c5888101ad329609d899180ea4ffa42ac17d0165079e25284ea827b04ec0099177132211848b593a7230e079c09e913721321a2c51b90e901e232943c28577064e215262fc18f26924e9409c499183ce04f489b9177132243a4612c0130d1610643ec87e52312461c3c28577281e4e8a4c8d177213204ec009868b083226448c38663146e45ac02184318aa210c251bc04d092e4c524c8c7e503cd10c6218933911e104f609d807522ee004c09e898f88ba1184a0e413d83ce42648bb813b00ea257c8c481bf00261a2c20c899121d203c42bb93a31206240449f896f12b6223409e831d03da1a944c79184932304ec03a81bf00261a2c20c833d03da1a948c288fb0aea112c481893f12b6263e3f291870cc64f1c35c48fb8276054c00d808e91e71a2c9b5488f80ea023a0f3d15b002645dc0f3845d08c245ac217813b009a209242ac13d0f664f5c447482580ea02520f3d15b0026079c217c201226d079e84c898f21d226448b580130cca45dc47d81e7085e41b20f3c13b00e6312c0df9099002645dc3458e571caa0a2c04781eb03ce006402386a5068e03b4824918526ca185c0be81872692209460a8903184a1bf442a442f8086004c332813b00e61a2c20c8e571caa28dc47e8903132e24fc479887712b610bc35c84af0e3a317c1a383431a1e41240be809d098202c48c182290de1343e122815498bf1c740df813b00e6004c0f6863f0c921a948c286eb0e3e460a625c1bf06924aea51bc1bf18964efc0f586a52309264609d93a7092e4fda4c7d15b213245dc09d80f113224624516913700ea263c47d4a2d8402004a4c7d1770d52263a4c8c4192751263e0df81ed03d60c741458c4b20da24040c8896f111a04e247dd15b0026084c8a447af8b9a165a2b6c3230aee343a09dc0131f6a085c8ad813b00ca26448bb413b9f6a004c10b915b040644dc09d897d21d2057c51b914900263ed41019137037e04ec04186ab03d60a348c2821722b6257c8c492a70fd64b748c5880916b50c1613480d882771ebc84c801322ee1a2c20c8fb508d20c142ba844b11fe262c4408203226e06fc10b915b146e452409d90e9067a01fc95c81e7031e09a414580db20d9) (q (ReplayFast.packedGroup 6 0x43840c79370827301d495d40d5892e110c03a91572576084c8a2409b8c921baa006c0990a46220440b88e31ca6394400987430cca034c03a845d208a11248be86890d72255c4aa92a910fa18c49b59047008e1434352918903da23dc134831d067a439c033819101aa026c001800d25fe04e425784b902b245ec84b825b03020332822c6af054a4ba281fc6cf0142089a687c0672805220624584a122f1205e069807511c64aec8a346a1a6d612ec2c44141a5361ae2069c14120c602640699065094207f4837428787be10420a0cd0f0026034c04c8141225e0a1c2509138850f01ac22e868b0e864d2498b8955092e0a1c89941418132128404c845d1a1e01bc482842f11fe4e7434b806b028209bc06d86a103fa4f3a0a0c09908ba343c00980d3092e05048a246a19102036a0a0d14b0cca01bc98b895512024e4c47f939d11fa4aa434b86b928821c74394914d229e1b2c81d90910282508c039934a82831ca48a7806b0322036c06b826903be00340a0857722a61a8440b503b80864c648c084af0aa24e648a850378cd202740208233016a4aac98c406984de01a404e80410976036443f887d10ee245c05a82b50a41343e04c84a101a6026424593a2931f0f7c4d44881831e49dc0f0481f89724bfa39fd2ff0b13503c2904523891650ea147c043013a12ec42a40d38132128404c801311c6034c831906f20d650ac4c7849720d2117414742ff87ce0e8a147c66511164dac81a828f12aa4c5c225895100e64184100857720ce1f64839428fa8821ae4838871d0e7e080412a9075288a419a143c6650d71034e471809908ba004c24b80d31c82390c89c9135226601ac3458665269223f447f931725524e744aa936b28821ae481f913b0e3a1ca439f8255058e0b3489e914104d20a1c147840701b60e8c0c793c301f201cc0a740d388ba207c2c4845d2856106403788fd120a23fc9ce931712aa034c48d92a900d2220472d8e5922da43ac9e780db01ae09a413c8003013a463c825804712a250e4a18917f0046153c0ac919321361874094851f0a460bfc257871d1a1e0ff4165488188ba01bc98b895511fe4e7447e92a900d250aca208881206e036c06b826904f2000c81d866525fe1ae4257871d0e7e055416582550812465a81dd16f22e209543aa82c6a06f1174037931712aa510447f891b206e06440d390ed0a3e09542578154a06f16a43f58b5703221874877488180de4c5c4aa88fd255250ac81d888126d640da069c42f00d206dc03989512886034c06b809d208a40de33286b90e7e1fac82740d3a55201a40db818f029e05449b880ef063a07840698857212a41140219036a12b4dac01f90948b1343a40378901272623fc9ce80690b12457487593cf02c20c7c9d6458980de4c5c4aa88ff273a01a4a1594410402455c2c493c122be199406d82550d7209a438e82c6a1d301bc47f939d120a106403481b700e625442c482012885207e034942b08ba45e48b4820122b2207c874517f88121d7c16550e9a1ce064433290e9208e50b4a23895512b221f448d80db0a4609a438e873f059610248bf5447a8821ae48bd871d0e7e09548bf944588120b32874c09d21d24daa40fd16922f201a40db807312a2207c823544380e62544825809d01ae063c0a7937101de426c01f8860a883198439a86b8866f0cdc0a9481f882e02749b58041103e23c2a1fc2550de150f61ee840e903f21f442980d701de207aa1dc49722d1205e38e873f0e36205c8aa4135826a215aa1cc42d230212bc25c865f231a09543aa93cca76717c42725043a7664daa2c4d15d208616248ab536b80824daaa1bc66b230150d62b593f4a86719cc21e5431a78e2d0aa17c5c70c5550b630e87eb22fd50ae346869722f130b60b08323185950a638992e4a84f0eec0c4542587be0652a11d0df21d607f4870542187ca0652a0fc2d501f950760238092a5874b0c8ae913103fa450aa0dc5f9030d2206033904522da45a404e868b032222049a44a8181ae2a049ce8014a1cb0104345936b2766112a2c4c04126d61a2c2c4503ba07643ac87390e50d1601ac020858926d550561469188a81f246c47a54018c1a065a9fbc9550d7115c62b89272a7c701dc4c953e18c3206729edc4a901514f5e7288e530bad4f3e0c890eaa78f185c0cb53c38322437a9e0c19121c54efea009318a75319bc3a786c4a74b1f842b952e9a5d24562874d0e901ad4e8e8bc913503fa451a9cfc6a308b54e6e345874327134d2499ad3350a454df63a18731231d4dae25d92fea69703cc92f53418faa1f843c7865ca67717142e6850aa6730f8c1a652e9a28e084c8bc52e7909a104a96fc84f0825229e4d5899b250106ce3069268816702740be803f016606cc453887aa58f17cc0c352c3a586452c0fc9138a5870804109912ea5771434957c28d252b1a94972528f9096104a941c609270549de18e815098af185c1f692689843315c61881a11841497e0a7815307ca26a630b9268933b1f6c209499792da1c024cac6ab08b5264e34e845a931b4a2c9be498b80f24e7a4bcc17324ed18be036862e92df1fd492f495387664a0a09ec41f02792546023808e929f01c4047443f8d3210fa4a4c7252829251e20c93a2927f17e494a41c9836a07220bfc16f02fd10ae20b842a885b105c2164433882e) (ReplayFast.packedGroup 6 0x8440ff91eb236a439c89b80830ee6490c2339250a2a701a48a9902c860b45c492b40b180d240b418280b124ae455c8ca81f5041646d4907906d22b3057c894515780d240b47a88f4f0cea07648ab912922ea01fc873515780d240b40b1815b241e0c1c86c40b180d240b418280371ea23d3c1018217042a083c8da920f23d646548ab8023010601fc03d9243225241fc0ad809d24fe436447e830710ee074c091822902f602c28abd17918a218fc0ec81d705fa090c96083a306724b32182c069205a00dc7a88f4f22ae490c8ac907f00be0234437886d10ee21f418292570406085c10a820f236a483c8f5919522f7020c3558c5122f3092c18181d2860b01a4816809d00be45e48ca81f5236a020c18292d8a2f31a74034902d006e3d447a7867503ae08a405a84af22f248c425d9251090a1b143b991eb03f646d404190e6a2f311fc21e515980d240b48b6925722b247ac8249175a36a07fc8b8c7ed241d45b603e8069205a080c10a91b525c647aa8abc06922ae40b28b5c1d903ae0c0c8b4c24307454566034902d1ea23d3c0fd8207236a465403d90e6827300dc09c51578d22019401b93cb269104e602f813884af01a48168257232a454e0fa91b5040e47ac10792570416483c83691292092453c83f9129032250c28a7c06902be40b2687d39d1a1d098624d86c484af01a48168875241e095c8da820303f6098243ac069205a084410b8261a3d6495c12690ec84af01a48168f511e9e095c8f582150fda495a12bc257049a075c9c2863f0c820bf462892c1004207a41138339074504e69e5927e80d304e48f58069008e0264250925703fa223c8da42578606095a034c069212e4942034d3b9027247ac82e914f225248c420b80410976454c130907f013a019c43a807700ea490c8da845f00d121d68a7912920ba04e48f593fb012a436402580f1232a06d4117885310ea02d2130d14f225204e403893fb012a4364025815904c246528a9c13923d6117424584a12486495c03687431119453e82e813923d628dc918809908ba1274250925124ae12ec9b587430b1144f648d8520a26b1f8492d51338cfe0762876c67503ad43ae2a0935e84c3145491881c523d6417413084e9045e12ec61c50e982fa2d7a12bc25703a5439e34f867511ee4b940ec88fb03ad439634081d8a0eb0aa45a24a818722098a00ac879002904e6218813883d706445c14139a0ea46d4a0a925900ea07ac83f8a81248601ac93f88fd11fe4aa49ce891b0272417404e909724a2036413492d925ca495c31f872926d6148491884af009a125c21e5097893a0262837c7730d8941ae0268493012504e683a91b500ea011c049849d02712a0e34081d682732a040f59075027246d2540d075236a01d4540905d008e41ba540c1eb20fe41d48da906b21b200fc04e8075091626542c693c72252019c078819115062a0284ac24d03ad41d6218906b21b2026424b848b093a1284918924324a2495c021806f11fa4aa497f936b095e41740aa824d03ee4652839c04b03a541ae024906b248641c603b906f89160252835c049111e46d404c84972462128492b849d24a207ac83f806b0d1611749a488fd25524dac82e80490402483c0fb9195049a0c1c0e9506780e6023a0f5c07120d601c404781eb236a0264025919503ee128492b41eb83d6483c038828b259a0cf419c808f003203b4821c617033107ae04c845d00e23d447a7906f232a012c9c8925720ca419c100905d236a07ac145863f0d564b340eb81d924860b4c125824307460d1c1ed9129059601b4297934920864942837c20d03e6495c82491b4a0d748c40268497012541a62508092a0cf1a1434681eb23694196038895089df234419644e989d216fc27750618dd21dea825c5bb0a110a6e14d86a503dd40d614d92948acf00cc0a180ec8ac30f941a740d38ace1582006c0130132034c00688e320d6412c830806d00ea1174250849720de41a48329067089241cc2bb90e512a240d2832c00d0132034c471850d094241bca0a821320c9412e00680d300ea0264250906f20961a94a0a88f720ca0cf41099066a097238c286504787b61032822c0410976223281dc8b911b922362908919122e4aa498b93be910301ac93f827327e1205e07992d284b70b4c18842258d524b920f6c5a7024904fe112865c81ab255c35c40b39a1e223409f400d8132128406980b308920034035801300ea026422e849701aa07b412d86a5231223dc134833d11024e6c8c8881721d52206035915321c2205e68793ef128d096e035881704b64df43459388902f452c8a2914f0d16199439493b124fd035604c849701660034035801301a6117430e80d50fd6464c8ba91550d1619943a18631a7624d22291c5cb0baa142a059c099094202ca06dc66f1299035622181388167004c0698075013203548ae849722da036c0f6914b07e602cc047425ba31e4df499a927e8167011c024904b213612ec0b380b281b7003403580130132117430e919301b64d2434987d12321036e47f939d00d6110c06980750a1a1a9497282691a1e036c875818f22d507b600684430272034a06ac00d00d6004c22180d300ea026422e868b269223f447f931725524e744aa944101aa199435c871d0e861ca409c914d229e1a9436592e5207609a48488d0f01b6)))) (q (q (ReplayFast.packedGroup 6 0x2ef41ee947586e6103a697c3d10436077ca3a827d0dee1bf469784cb17e534be69794778c2a3472a3ac8bd117e22d4469945d06ee0ca2a39c1a70be62fbaa38c07f259922de1d582d106b6071c17a88b7048151be33d81d4a8d751ac5c0546d8f7e2082a35cb4f033e2da2a34cb8128d2069c5a7546997de212c5c08b4f033e518c5b4427b83be09eaa33c3bb27255196425939285d30ba40bf497792ee0bdaa31c5f3271d51862f7938e8b63210495844c9899216c430f545f8776103a2dbc3dd057e10422abc2f91186232c46d89150b6e155aa2ec21b055608f2a2dc6dd0bd22012a2cc5e90b5951362f9944ca8af129427248b7918e22daa2ac2d10f3250c2a29c9230aad4dce0f1937290bb217449c54518dce1b8c32e544f879a2042a26c849271d4f0642593c0a89701c404a5449875e1e644004c2f985e2e02a23d20f0af95036160940ca88b0d9415c83faa8871bf4409543b85a60c522e3c5c709d550e633c93f4a86f21ac494543587f649ec4015431875e4d7c400542d8d4a07a2a15c5f30311508e9338812a82f1c4c14f540f83ea4672955c3b905764aaaa04c1df06554e2e2f6938aa80701ec01953f18dfa25ca8f5c64323d54fbe46088d4985f30bc5a74cb38be632ca9f1c84b08214f664d189270c3d4f3e42693c186e6104a9d1c841082130be61781a7033e06945b48bef17b649843048be927460a9416082bb17e22eac9e08bf307c2211c41093c38fb2103a9e0c3d50be6181c37e884d0c56145441486d712e725cc40953a3833e2da40d38bef185e17cc0d28bdb0c124ba45f98cb317e24e8c37e8bab07ba4eb64268410a7474ba45f985f324c22fa4426862b0822104c28a83dd07b60d5c5d58bcd025e181c1ec88290bd21b5c40989ab135a26bc4d8899b11a6219c45288030e92064c1bb826f065132ce427938e98f72e040d28b4e985f0ee41e08c7b196606ac0d08c2e9967314c0cf8cb2a7374dfc11c48dd85a2077c46e9399918209f295dc7ad05a24aea9c9c3db06e2103a9c5c2d127130ebc3cc810f05f2232c4638869133e05fc40280ab0da6098a9afc97705f14cd61cb825ea5d30f844238410a5c7047c0c452bb93662052955c3dd08214a561ee82a0a4ef17cca13526b8f5a2042932c2d111b524d649a84c2a4b70eac2f180af24af043c0bf524383ba0a7a907c92f136147ae32886eaa36b0f6c1b69264a32b01540e9517f8cea07528bcc5f3254145c60ea81d30c7e005c972516b8be6062a8b4c675206b012c0eb502d891a4f8a14dc07924d50a6629f829881eb03d416f40d780f60a6a058c551286d01a606b80b1060a01a48da430580f640d2034c069205a07fc1018304a2b31d6436251298cfe07527a8c4010745035e034902d1ea2483c06b81ff236941fe34c86c4a0bb19cc9ec4f518fda495c06b91b500d2080c81648758d0245fa223c05522b1035e223925722e201a481680d7042247aa320c61324d1111e034902d01ae08548f5433980aa19fc18781d8866b24b42bc42c580a610ea133c47d286904e634080590881035e05886a520fe01a48168f511e9e0a3497281e90042005c06b875b24ae085c107920f232a0ce419a91790746090c09ac6cf044d035e058828d0d4a07a4034902d01ae190438d861507ce208409a92570cea46541058267241d04d6058828d0d4a4b9400b81e900d240b47a88f4f042e083c9079195066a10248bc91690589035e058828d0d4a4b9403f8083002e07a4034902d1ea23d3c06b9257042e083c907919506720cd48b540d7a48610648948069205a017c09c8267241e082c0b1919510ea417401b809d011a21bc436931710fa4d2422380d70c6e04d209cc069205a117423181390d8949662eb925181ee1532918c28b058d464607983070251463e2c6847d1329462618481d8a2ff01649fa517d89e2161e2c385810bad45ee2b58858a2eb1a04247813c892319cc248813c8ae3015c2b8413d80a604f249ac913126914162808504a2db246c43851598cea455e18381d8a2a719b498c514f8ee644d624886c4a1cf129c36850d98d3a1b12628c2d3069d095e2ce8992827319cc91840b1a4b201a481680b1006a04e492b8c5104ae41740298051009e48c48ca90d903ea081c105866d236a47ac907904920da41fc894805f229e023443792a92302154489a4c5f8ee60b32628c01700360064034902d18a247ac873923108da317c3b99250a1cf01a481692cb0fda4654105920e98bf1174034902d08c6490c34e87ed0d8a483c33a820b232931460348c512059095e09c925700d240b412b91eb18a308448b842578272495c01a801700d240b48ba8069205a412496c907f04d2017c04e94092486095c046941710d9095e034902d0b2a456209cc035002e0064034902d04061a1c10b8215041e46d490791eb232a016402a80512462436482e846f04ae490c032813922520cf49668269051641fc04e9408827301a4816806502b603c409c907f05164b34076831d18bd095e3328069205a11bc1079195042a47ac10b920f040646d47a88f4f22da25f4355907f2252314402f815b04960c0c04681d510de19fc954938b24b502c692c8069205a3d447a7825720ba02c48a9919521ce495c1018217042a11a48da920f23d645ec92150e7a2a6465422e8069205a3d447a787ed241e) (ReplayFast.packedGroup 6 0xc1497288f712ca4b2c8bf88630e0e44dc1b7845d1b9a3b1c4b3c4c1206d25963f68e4890c7007c1c5839900aa19d48bf93430f061e7c18a4783873217444af8db683932a8400e801f07160e7413185d50b960e4c2e183990ba225bc89a829f0392081c10a821112ca1e0c7308f3710c63b6a4b2c3990ba236546d78d9f10c719d434f895f1c2d1e0e2e185d51542172c2e8896f073a0e4c89a829f0392081c10a821110c613b41508035003a007c1c582630f06259426094c692cb08cc5cc47838f063bbc33489490982118c4aec965258a4c623c1c691083208cc364869f12ce392476386750cd22524260865d12ba2aac3c1894a92cf1a7c1cc85d120da257c4b386751c2f19746dbd4af0f1d259e2e584430ba2165c7268e1d1cd213042bb8cda90c7007400f83990ba2016472c89671c9107261ce8393226a0a7c2e185cb0baa17444b78aa1003a007c1cc81c910c6109ca678209040a35cc6af89678d3e19cc4af865d0fc61e3a431c1c91a8608cc1c5839d04c617542e184ed296a35920e4caa1009a0e2c1ce82631b6e0724a67820927223bba0e4c39d072644d4550804b1bc6170c2ea804d09da012414f8269006a0e2c13181c9296a36520e4c725041208140e484c1272236ba219c55105e633320e4c6690d9205cc64286df12ba25944b38969258a218c380843303921a14347810f11ee37e419f8e169b6f17540b985c31b6e35ec119804d009213b477b8e110982530aa67d4cf00b201346a954cf9aca012c7265397867a4e5aa64cda308c6368c6d3846d09f636aaa63cee709f652f2a62c17702ea05a40ad8e491c3a0cf40a65135a26a5314a6394c8a99b39342318e50a997015c6f654c99aa652e410a92e50d3e3962a63d4c5226a52e4103820925ca1a7c6b954c5a26a53146ca820903e236bc96c8d96a98b170c2ea8aa1009a13b41c5839d04c644d46f1804d298a52d472654c5809a08240f88b9909823bbc96c8e78a98705f464251358b8617540bc8177259613b4550804b07160e7413191351a8607ec6cb92e50d3e08546d75135846644d4a5ac4c1173144d66b281fb1cf24b9434f82151ddd37168a48aad8b160d3a550c38b073a098ca5f913507160e741318177072605e45568aa1053e06fc0198de313992a866f18aa1296217540bb85cb02f237140df8033296710842894de39bc652cc6d94de3845e08cc72e4dc59b8a09cc1378e8c9b8b17542e585c30ba237141388de2a96305e40ba80ec955b44d41c5839d04c617540bb83930b8605e40ba8eb11b363ad47228aad046a13b420f8033037e0a7c7388aa104f203b46e4513587160e7413185d502ee170c0bc94b11d62366ca5a8e45155a13ac276841f006606fc738864f0c8e07dc756875922692ab6722823502ee05e455684bd09823aa4750841f006606fc3238e71087a124ca60c1f51ab552d61c5839d04c652faa58c38b073a098ca5894c5072652d414e94b50baa05dc2e18179298608cc55082af297e52dca63803315721d6427594c0a98f17542e5842115761d6428554bf82ee05e4a5f54c5a9620e2c1ce8263296a17542e184ff09d65304a61cd9703e207f46ca90ed1b5d53060bb817904662ab4a5e84bd25963a040f88012a97f075c0de864500652ab60bb8179155a2abc01954bda97a12f425c8da2a97b36ac2608eeaa97352e40f882071aad52e672081fb1aa552dea5b820903fa3902a5bce5903e23a12a58c38b073a098ca5a817702f23a24a588033037a52daa58c38b073a098ca5a8e89296252de0f88e5ca96b17540bb85c302f206fc019841f0c8a13b4a5a8db3296e075c72e54b7883e3bcc32286a5045e2abc25d8f1f04123ccc3ac82070d8a127c6bb54b58b86175420f84ed296a08c455794b9296e52ee1048daea96f170c2ea841f09da08c455794b91b4612e4a5b8daaa97308c420f84c1097a3bac1048eef296f1d6436b8abaa96b191420f94b504662abc26081d71c9952d60eb8d94954305dc0bc8aa1153e00caa59c2311b2952c632281d6a95f0c240ea46e18dc21b9432e54ad838206fc14e54ab8bee029c04f85d7071a062aa54c1af03622d02a53c145029200caa52c41f08461392a51c3e50c26052c0cc4d1b8bfa17fc68d54a187ca051c0ca4241817e063211dc24106f208ea3d7c60f0f5e144a9f4c52b27d1527e5b381a316fd4886910901508c648ca9e6c753279931ee22f846d1fd122de63d88b717b552762f28799100a4cac94445838b06175aa4dc2ab0dfa47a2a4cc7bf07ce1854410548d874e0aa4a46518d9f724634101913a8ab7248c2ad54978c1e1164289549587d6524e3de86111041524641e87bd23091b1e3de86c68b5b17749ec85aca91f0a9ca46c21b0479522e38883eb1045522635481e8a90f02ac0c254858f320be2a41c7dd062d520603d92cca8ff11344ca834ca8a7514c4cf547d8dfa51ee1ec860710250bde46382f6a8f31b5c28d8972a8b719ec0eb525b8762496c3cc88a1134a516aa39c5e9100551ae07b94698f12153295cc33d00fe4ae2a09c2ab27e134be9b08814985f211ca0948b7970222dc4268b4f034e2fba459c8db116608e245bcc2f28d251ac5cb83bb116e0a9415382b508220f7467548b7a8d22fc45c08b4f034e51ac1dd939328e62f341dd818b0db2062407f80ab06c604bc45b8d2f1756)) (q (ReplayFast.packedGroup 6 0x1d0c75ec4bb17f53ae60048d431d6a35940e48d871d7235bc27c87531ad6361c3a085cb0ba207f41098d571abe1a944af915b1b06353c2cb857718113ae63a086a09d6b07240bb817925963aa61048d529d2313e47734df189b24f32471c0650895218e0bb817300aa04920e4c1c91d5a366c0ba886311c63a943458e911ab601340258ea11c8a118410681f71be23a747388ea908924dac9cb8ebd11e2388498b806d0aee112a748c20f042e11a41018e451d3a39c402a895f1bea3af4032803502ea4e5c710894702b64f2a471c863006a07247568d9b11c6356c1078e911c8a01546fa4e9182ee05e410782170406391474e8e71259625f466f86ab1d423884972846f02b63a4475493d126d53a461ce83932579385e0bb81750b1a053a66fc06500c601847528e7112fa3882431c17702f2337c019864510c52c8610b820f1d3a455c72248639642072475680091bc63a840bc817719be00cc2108ea508c237c46ad894d042e083c1018e9d1c8a39c443181d899bf072466f4df182ea127445b4de38cf2123c691c4d908792c860e4817902ee2c840198cdf9d5a06f472281bf03ee39c2590cea903923ab46cd80090baa05cc2e18175083e19143298ea109ce12ec52b8a8916421c743754b21a6d623d448d84bb08d6068c29241c99b3617540bb85c302f207245908033083e3a8466f8ea91a13139c25d89ec99bf07244a680090eca19bc1304b21801219bc1ce838b037a195412e8cdf07160e740de825d0caa0724004866f1b3617542e583930b863aa46848ea109ce12ec37787630e9e3b0c75a88231642202475e92db0a1134260de8e45071605cc1cc93bd092a37d49fa85691d720c64179817d1495337e3b286ec929b05dc0bc93de91f3149c36244338e9e25320e4c4331ab60724750801d003e366c00485d50b9623e4754846d19be122475280651a121a642844d098cde0e642e88d091d6a1b2c9a04d09a08a1cb43f38ec299bf10cc6ad81c91d42002447c8ea908da366c25d8c8d0cde172c1c98cdf0d8a4ea43b187d51d6a3b0c4118ebd19ef20246934cdf8baa172c34c869d0a1123e6337876509361fb43628e9d0d3e07fc7384433839200243378049094210cc3b286c50d3223e2219c1c909423a840258e4500920e2c1ce825d1b3605d47548c8d097610cc0e38cdf1d4a117c45b4cdf87160e4c1cc859525b61fb4710834f1d7a3a74188832319ed2a862e185d1274a348a4b7c6490de525963b286c491f33ad46fa8ea10716172c1c985c3073217443f087e70faa1fb475c85731d86208c75e8e9d062a154440482f11a11072602c804d1c8a356c105885480132a840e480091d4201640268e451ab6083c1058ead10ab1fb474e40098392366c7588aa107160e7413185d50b86109c33484c109da259411a8e4500aa37d40258d5b084e00d40b985c30ba221544b7931911ea23e443c887303aa19fc75c85730aa2340c64b8107001125be237917f1d5921560258d5b00aa0e2c1cc885508de3ab43f687e10629215602a8df50096356c01a931911ea23e443c887312de0026046800910a925be02a8df5009605946ad49658b86175421384ed0392366c75884c115420e2c1ce826312ca012c02a8d5b12de337c74e82170fc23ab266fc96f187319fca57496f9bea109c2e185d11d7215cc4b749658b86175421384ed0392366c75884c115420e2c1ce82631c8a10cc6ad805b187225941858eb90fee1fac7614c399ab639141058e9c92cb13040ba8ca102e630e4093808b03ea334c73892b91c4204c42cd8cda886705cc642804902fa37d20e4caa107160e7413185d50b8607246d9843309da3bcc4b28d770096378c66f8df11bfa127478f4dfd89762e626f8cf0d172e36f62308dbba7223cca6dbc175116d337e0e48aa112ca35dc0258e5d04123ccc668c48d013125960e4838b073a098c4b282151e6525961038e5d0cea07ec10881d51d123b5c34f886386de23da219c059009a39741038d768467027405a41c987160e741318aa10392218c21982330baa170c4b28cd109d635bc25e8b9899a3218c1c5839d04c62a8421982330baa170c66f8427098213b40ba8ca102e632141c583930346068466e8cd10c52104266fc38b073a098c55081c910c62594219823302e6359402b90e91a952aae10282091abe1fb46b94965886608cc0b9804d009225948748dfc92cb170c2ea804d09da012402582330982259c6f689651c0a1cf466f81f11be21a94a1449658982170c2ea84ed07160e6424e84f919a638042308e090fc20c643f6896492cf05cca6144339a86013402580491bc636541048daf0fc236346ca8da30716170c1cc85d11b760c642b9843290c7218c10a8daf0fc21f9c6dd87f71b79218e0e48aa110c62aac6db8967042a13fc6ed4967842a259c77780591c27081c72c496788c6259a6dbc4f9042a3c22667c4c108de4c62555c5d50b8613ac431823307160e741318b99097a085478d4863840e218a4b2c5c30baa13b40b985d10ae625946658c8519b21e640878e1292cb1304a5e8ec71df637f43ac82f10dae333a431c863010e52e41198aa107160e7413185d502ee170c2e881792596015433a84ed04222594a57857303f639e46f88e91098225be2a88cd892cb07ec73a48638422072434c8aa107160e74131817702f2) (q (ReplayFast.packedGroup 6 0x21e41198dcd060a2c0476d442d82f205dc9658ec702ea4c64216862d0a9e238c43185751bf2053c0ad8e24820b4aa49df40ad839209840048df1002a017c11780ad10da4c5c550810508fd2c06398852088ff17542e585c30ba24f5c724806508fe41b44af8e1d128e39a2550c2110391214e36584858e9e1bb223fc06f1c81041611485d502ee172c2e181792596139c080d4070a1102b60e482611be2005402f80ad00ca018c0308e7d1c5641b41088eca815b0724117803704c237c400a805f011a07ec10880ad1cfa3944765906d088e38ac0ad8e00815b072415a82b3054e08440fd822f04c237c400a805f001205dc0bc84190a42245c98b93490d0a1a44056841f259639047308f231c9102b60e4822f045237c4130801500be00242ea85c309ce501c77b80ad1cc23b6c2238e10815b00dc1ce838b02e60e4c0ad8105015a32246478c990ec61d3c206829f20da38e2056c17702ea02b40848101085a23c44298b171632166c3a7814f1c71041607f8173192a0424550405f8baa05dc0b985c302f205d46d78d731e363c2401b84670832019402f847f045e39640de92cb09ce128c7778c9516022c1c056803300aa3824082886f011a07ec108815b1d0a4f347694105a552215c082842c88ff36bc6b98f1b1e12017c0328467006e17540bb81730b8605e41038e59037a4b2c27384a31dde32546698b07006601540e58e0919fe041c087808d266e10b202fc17702f212ec9628eee802b37c40e4847f1ae64ea40e48df104c211fc78d80151e6e1cc46b98daf02f205dc2108485037e00cc01a8eef08da12ec1038e5900aa382477f805f1c613bfe4be907e80bf01840ad8efe802b07241308df108fe35cc78d8daf02f205dc2108485037e00cc2ea81730b8600542738eef0976081c72c80551c1205f45b5401580121b2c6f8847f1b5e05e40bb8421090a06fc01981c9073a0e2c33c92cb04ba39640da822f0de6015c7048d731b5e00d40b984af086e141c6ed8b9b16be272c02f809d0466041400a447f890a0984004847f1e5719bc365874f0d5617542e1905d09ce1baa791c1bf279511fe3f6847e9dff14848b6808c88ff1f9c23f942904c2172c2ea850f296a170c27381c907160e4c411840d1dfe35bc6bd8d651abe361c25d83f51a2e4b6c95c4eff8726172c4118f2325b63bfc2368ecf1e5e52f47954eff9d8e3c0c77f94bd87ea20245f354b5a992350aa14c4891b6d11fe0e48009090a0e2c1ce817902ee4b2c12e847f02f205dc96593f38fda3af223fc47f132a05e40bb8421037e00cc21386ab1a8635eca67822f280a41743b194910f86361c5d192b99012360a242d2b91aae12140e481f927bf1fb46af53cb8cde0e642e886cb0cba1f8c3eb878ea57312140e481fb04221fb473a4f239e4611b477b48f98e9e1baa242cdf111f109860e48df1090a35cc95c839d04c20e4c27d82a103f64b8474252b99be212146b981c91b5e09841ce8177072605e478493cb053e4b1479b8f090d2235cc01b8eef08c64ae29e8c17702e601541838122a57301940ba9349042224147698873011a05940af8e09257238c29e6d3971c614f2e6f884851ae6098479b8daf03924f2c7778463110252c46ed53cb83924ea60bb8179258b4b2c70948f99ae64b140e4448591f209842ea85cb090a1a74289448591f2098400487650cde4c8c24286c4a7233b2c2318ec691f30e2c1ce88f904ba00243b2826107264e4422e9137053e52c29d2c66f01361b129c8c175093622da9a0c037007a368a991c5d50b96144a79ecf3d26462e541558be4a6470aa41588ba09e7b2e3c5da82b717513af610382111c9123e6004866f0eca1bc4376864911f11e0e1b7831484c30024365875304c21e0c33786ec807700ec01b8d948f0700241308df103921e0c6b94eb588c64c8a3c1c6cb03f6081c1088e851cb23b4c0df86a50cf652fc3c1801f0cb909860048df103920e741c5825d04c23af46d787530cf63ad479e532389f23c2279ecf3d0d4a4b160fd8e84a26b15d44714f3d89f23c2403291351e7a1a4c0fd8e85060a4b946ed82691d8544d63ec907f84223b4a761c09d27e53af634c80090d961d4c1c5839d04ba19ec47c86ea84c337c4004838b073a09746b986990cf61d4c1304eb582f205dc965845d09f23a4483f8d729d231174748846320fe3c22748c45d20fe3bba6f8c009073a05dc1c581791d6a3b0c75e8e91259609746f84e9189f240dc23784691d2140de6b584611ac93af675a81c902ee05e489a92cb1d7a3aa2761ceb502ee05e47619037259644d689a846f08e23baa89acd6f08d6359281bc1c9042a3aa2761c1c9042a3b0c75481c89d873ad40e4839d02ee0e4c0bc92cb1d7a35942308d6b09f60a840fe92e11aad3af610a81c89d6b072410a8eb49be319e46f84eb98ca21bca75acebd206e3ae46bd81c90e563ad46b28d430d4235ba75ecec31d7235ec0e4872b1d6a35946a185d50b8644d46b784e71d7944d60ba8483116d3b0e0e48eb91af61cac1c58173072605d477d90371d861044991503782ea14bc45b4efb8baa172c2844ec383921fac1098d5e910302744404eb99d6a350c0e480091d721d440fe82131aae357c35292e5060a257c8ad82691a8e360c6a7809d0d12019c76184f927e635aa761cd431aca17542e18d6f09ce) (ReplayFast.packedGroup 6 0x1a843b687650ed20a842978db70076005400b8099053a1d147568f3703923d023a2c46f042a378c750403b802a37246ed803b042a0a7201dc03b00ee37442308dd48e7f020c97046a1892618b6316874f0ea61d5400a85d50b961a8414e93010a451a862ea85cb261918b63aa874f002a01ec0388523053909460bb817304a1148e2918e71042a3a12291c1fb04063ab2249c5d50b96143a1f9c2111ce90a7600a80171ab60a746a3807b09260e2c1ce83f304c643b4a5c43f38926005414e8d4700fa01ec03c8d571ab60e741c981f91abe148c6bd829f04e21f5c1f94523804a009c34c93ca8927005414e8d4700f6355c6ad81fd1ae50fce6a78d571ad6172c1c983990ba2360c1aa85970aee0c9c673429d802a0a7403f8d4f1a86356c1c58173072605d40c88b5d155605f46a98d4b27a2102c6af83f316fd121681b8d7288ff236c4a0429d81a2356c1ce83931aae0a74137817302ea2d845bc819f168d10ce33786c4885b05cc0ba822f9382271c0d089de83930fe41398ba8815b19143238032807719e402684931a45005605681c90866005423f8049009608bc0e482091b2a37b41c5839d002a012c12e817d00760724004838b02e60e4c2168b5f0ed20acc2088b6688ff023c00a422f845e02b40e48433837a06fca5b442d802a07241ce8177071605cc0bc8b7313820ad40198b5f00960972117c03b002a05dc0b9817902ea08bc01980930a5a0a3e4e089c7034627fa117c015015a36bc0e4839d0716012c024825d1cb23824117817321d102b601d8015001217541ce85cb072619bc3b2849f0d8a1a6434f869d053e52c4289403b801202b401d828f085a18b478d442d802a02b4147803b0d4a072400488f7085a19ec02581d904260dbc767442d851e10cc0e4428f802a02b40df8ab50a460a3c216846508d63b9a216c28f0a4602b401d86a525ca09a424286f7002a06fc55a81dd08fe3b9c216868b00d63b0a23fc17902ee02b40df847f006612142ea85c3002a2ad4684447f8392148c3a18009015a00540df8ab5007618b424286a108fd0a3e0e48523001202b400a81bf156a00ec3168305090a05dc0bc84210066012c024847f26d623d443c82091b860a3c6f6447f809611fa291c009015a17542e18015037e2ad4273803b0c5a0c140e48485073a05dc1c581791dde12ec29184210066012c024825d1cb2382411789668c5b0c142ea85cb0c591216056803b001217542e58305090a36bc316cf2b0a1512160e480ad00760c1400a81bf0baa05dc2e58179090a012c01984210a1512161048d948077121400a80ad037e07240bb817900763c6c77d84210066012c219c209002500ee00a80ad037e17540bb85cb02f200ec02584328077072400a80ad090a00ec2ea85c3037e2ad4273839d071609743168dfd08ff3bbc1048e4c886700cc02fc4210a1100ee114805f08fe06fc55a8433007611ac6d7822f1cb100ee0df8ab5086605dc0bc803b1542108401980350c5a08bc25d8e5926fa1cfa316d4bb1b2912162ea80150b963344284447f9b5608bc009443388fe368a080c10b293902b61ce839302f205d424280ad053e03b2056c4850e8a0e2c1ce843304ba02b40e4817902ea04040768aa10e262e8431687431e112a862ea85cb0b8617446d3822f27ad12160e4839d071610cc12e80090baa172c55086470caa143c24294b6954300545508ab582ee05e420f804d00652a860e4839d071610cc12e80090baa172c2e184e7296e501c287485384de273a3a2c4430866072477d862d296d1a5e5f48b69015e2e5a316c0090d960e2c1ce843304ba19bc242447f845e3932219c01504c3012c0474105837a012c0194101873a0e4c0bc817501da141c14f40ad9d0236ac00a81c902ee05cc2e185d102f207f40f881f91e36004c76781bd2596012c223841500663bac7028f270ae615440be8a5a80bf012ca5f403b88863bea00ac261007635bc00a81c90baa172c284850b03f60c14740403b801207246f88261002a017c33785d5073a05dc1c585cb02f202b4257810100761424285874f280e09749658e91060a041425d81fb1cf104166d38d970d2e041201dc17702f200ec9659340820b01949a481fb040e08444828d971b2a367c439844720da02346c6815b1b21040605684af039237c4130801500be00242ea839d02ee0e2c2e581791a8612ec6b292cb04ba0402056c009039237c4130801500be19bc2ea81770b8605e405681051aa64b2c27384331df5041600a82610baa172c284838b073a071412e81c9001237c4130801500be19bc42940ad801207246f88261002a017c337839d02ee0e2c0bc80ad08ce11b477392cb04ba04144298f10820b17542e59374815b07241308df1002a017c05682110fda367a056c1c9040e02b401b81c904c237c400a805f0baa0e740bb838b0b96170c2e88179020a09749eb8065042252e475e847f037e41b44af89051c3a165c73488730aee023455a8cdb298a00cca658c8c820b07241308df1002a017c08282110fda3b2a082c261039237c400a805f020a23fc48d81fb042218b2216cef7085a3742316c5210e8a17542e585090a160c1473a87e91d31041613080ad039237c400a805f04220412216c3051cf104163f6806502f205dc96580371d8e07ec73a810510de2464046842d11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0255ac17502e64d42437c125063102b60bb8179015921b684b808f0baa172c98741058c921bb2042c24f28b500260828f1f001235ac0428e5d0012041478f849b1919021600481051e3e342455a804b1aee02147798009020a3c7c032849b1e661a2c58c886f10d92c6600481051e3e126c7998ab5009635dc03280551c1a00d422e8175011a2c6410b815b1dae4e5c71a4ab5820a3c7c0048ab509363cca55ac009020a3c7c55a8d6b893a35da55ac009020a3c7c55a8d0989063c3255ac0851de600f4357800908ba2c6410a82171d623b5c9e88e0d156a3d1c5818f4b016223c498b927f1bbe01ec673c28b29612c0e33f9188956b021477992af0d4a0a3403f81e9282238d418e806901e2056c9d5486fa62e016a042c1051e3e123c004c009002e2ad47798db719ce3a240428ddf00fa01c4437408599ce3a246db8ab51de6002400b80851c6a01cc040886f9aee3c342348f33276a21bc9de8673160532263f68314810b3424673812d001203440438085156a3bcc0828f1f19122c6434e877320b932266738c891d11339e6db8ab51de6002400b81051e3e020c03a8f0d1aee11a479984910ce61a7c8a7839d07163ac4131820721da397255ac175116e002400b8027156a35dc23784631e663c346738e8910de0024013801719ce3a2434e81051e3e3224691c67520dd2ad600480771b7a3c32004c0091e662ad47798db708de342604c8d76956b0024799817902ee4b2c72e841f156a00cc0df81f71d112ad60bc8177259639740048f33009a083c6bb494d96c62e440578bbe887f0e741c5817302f2031c065805104bd0026004843f283a35da21fc009087e3a240fd81f51d623974028824d297d10fe0828f1f00121244779839d07160e4c2e183990ba21a7c972843f08424af4673877300a2013c3628e5d1c1a19c47a583190ae60bcc2a88bc0887f041478f800909223bcc0ba843f1e19016e23193488013253478681051e3e108404c869d25ae00243b98177071605cc1cc817920ba1b1432386710cea00cc02d87ed0b3a0c4c093494d82ea22dc0048443156a3a2404c8d7708c625347794ab58baa172c82493bb0a2525360bc8177259621be0fa8e5c887f118c45b41058baa172c28a894d0a1621bc0828db300a610fc2408077012110fe6bb843f129a2ad2673c17702f206fc0418032956b172c2ea85150a1510fe4a6843f1cba14542ea85cb040e07d47588e890106259a437c5150b861754272894d087e39740828db3073a0e2c2e5886f26b2097c00b80471aee07d47448967a55e143a4a6c43f1cba04146d985150baa170c0bc817519ce3ac44b3807d129a03b4272828b26b23a240238ab492cf339c758843f1cba145467f80711aee01ec4b34cff8baa172c0bc817501da0a44284494d820a36cc029851519ce3ac4437843f1cba05e40ba807d01da253414582bd1d1241740fb8f3299cf10fc0828db30a2a0e741c582a519b7097c437c5d502e6170c0bc80cb018a014c272443f820a36cc28a85d502ee170c0bc8051087e4b2c66d443f90de14542ea85cb0a1604146d9805102e605e421f8eb1049a031221fc0711aee10fc0fd8e8899b713949ac4c9581a2142a437c0771aee10fc74481051b661454437824d191307ec7584b0387160e643f6831503b110fe28a85d50b964c2421f486f80a217540b985c302f2033454184e4887f04146d98051037a14542ea81770b9605e401984210a1604146d9817900a214542ea8177037a00cc21085cb060a1422082c515015610fc6ef810510de32247444105960604146bb85150baa170c05584eb08ba11b472a8ef290df04146bb806303ba2c0c01b843f1bbe07fc58c8ed7088e3834437807d00f23c3471a815b011a21b498b89470fae3d3a437cb03088e383433a81051aee00dc0bb817925963bcc25d817d02ca023443792a910ee02c405b8f4b045252ba581c1051aee39745818c8d841e3cca644c07b001218b6145807b255e18b2581c43f1bbe02ac5818e89209201ec00a4b039cba041455ac1f51aed259e0fa8e88820b10fc6ef85150baa02ac2e5807112ce0024148828b1d12142421081051cba07dc6dd410582ee05e4082443f887e14542ea8c891aee172c068848b0a1510fe28a85d50b8602ac2758c891aee172c068850b156a3bcc25d8077001210842878c8d1d1205dc1c583990ba205e458180330092012c7068e5d03ee3ccc21f86711e960c642b982f30aa2340a581c647160610fc2358f32956b01dc0268ab50902191c21e4c8d991235dc06885150baa02ac2e58075001250542874c8981a214542ea80ab0b96322464693010029323664480d10a2a17542e58c8d0a1d323e03f833d2599323606885150baa172c146873f0a15322674481ff16321fb476b4b199d12080c799496782f205d403880ec8d431a9c22d462d8baa172c58c403b8baa172c316803b0d421db44b3828b16331cfc2844aa18d724a6c9b549678d421db43b587670c5a170c2e5862b163232340b9817512ce32245504c8d8b86172c315817302ea35bc6c38c898c3a30866108b89033e2dc258cc5d50b960264555c48b0a112a867a082031d31259e78d82031d011a8601d862d0d411d162f683b510051a8600a807d0baa172c284801500f601c414e87650a45072675684691d4900ee316839d0726) (ReplayFast.packedGroup 6 0xcde07c83369b23181c6c84d8d87a636326bdc6091af51eee30a87ba9a8f17c46a34dbd808a454a6ddc5e5289102c602180b09b6f17dc971426780ae099a6d9c081231d251e03689469b5f0f7c0d94da7a5224c0a6d1c7250d2209cc3648700927f05cc49f48ef82ea23ba6cfc6171aed2a0e02c8a82932b020c4ca41db80b2076a6cdc1890316027c95a4d97823a06323c1c2d3023e1e0a6c8c3d910213636301926a9aff182c1f388209af71294294850e9aef0fa4075819c9ae71efc1a7480f829650822d9d2671026203c2d9832511b53596306884f0c55357e30c83ed1041356e38780ce9aaf49a445b4d53853e0a8404f94029a9f0ef499a83128f771c5c3dd881c9a8f129429484ea96432c84287456f80ae15bca1c4d438bf2062a684c7150cb9337e29581e696434d9c03e850889bf0fac388929c89a70fb49f0433189a6137c2eb432f86620dec19746ff8d921bfa49ec661127924162fa84a521d521fe7b981f11ee107260bb8179039121de0cf81a716e121ce234846f1dcd21c60408e1690db149c9c1485789b21baa42ac45d0d891b8e37480c68c6f1d943754523804e4d3223dc4110fd2102a1f9c3f3169204245b143f3821e042c5a0429d8eca10ca0e4c1bd00a200ca078c6652631023623d84d91ca900ee004803b07e603c429181c904b2005404183f301e2072412c80150a4601ec04641c983923ab41078e4483930854709408d81e217542e5808d0a2503c61f9886d053a356c6b982591d51023636583f30732174429186a50dc6456c0e48215040e3c246ed8e311cb21064032867b04b200546d78027002e00dc04e934303b2075c1838309045238243c7815b01e2504413480d910fe4e7443b885711fe21c4119863700b602342578eef08ba39520e4c3f30dc607247108ea51d5a337c107868b1c8a4d2433d8259120a00546cd8873002e00dc0468b2102b637d2371c6e3042e085474e46e3a0fe3ab21f9c86d0baa172c337885504b2005414e86e30d3634241f9808300f6350c365874f08661bac293850a9a87215412c801510da0a7468483f300f6020c9914d098fae1b8a431c36f02a11b8e371885504b221b414e869f0fda0fce43183f31ce1218e0fd81ff1d391b8e42a8259002a005c876866f03b2009c3f681bd0cde0e2c1cc85d10fc21e3c18a865d0dc610cc2d3886284b3014412c485590da21546ad8d5310da08149ef485590aa4fcc72248558416081c42a4967a97239c4a608e448c5b0154042449380b2021201dc03b001102264c0879a807721b41c58399011200ec249867b010a093c02a81d5062a1f8460f862d12cd307e60f8d731aae08046af49678baa02242498085002e172c4b344938076022443685d50b9607b43168d091abe35ec2498d729a130224436803b03da18b42ea85cb1a12124c6a34d09811221b401d81ed0c5a17542e58d43092735bc244850a83db07b46a98d5703e6357a01dc08910da00ec3f68d08807717542e1817902ea02141278051002e016427386f10eaa00ec15f80ed092534262ea85cb191a18b44b385cb0baa4c046464ce79cda07d474c425180ae0942646cd091b3e35ca42fc85f2831307e6cb8c8c83db07b410581ff1c8107b673a81f51c9102260ba8089093607b460f8ce7002e01ec03f80851a9e083c6e18d4b1c39353e0ba8ddb1c62352e0af81911685339e60f8ce70111351e769820f1c91350e10b8d76983f07b4044848f09361db46848085049e01541668d43002e307a6a1c49b1a1219ec0ea838b07260e6418a87dd081d34266848e8503ea3962684c203041e3902646ced3040639d260fc24f059a19ec0ea808500a201542ea817702ea0db40a693050de24ab455a41ed8112123c24d876d10da05dc0b985c30ba205d46b98d6503da355c10081f71abe354c33d8085049e4f44a578051002e07541668d4b0ae635fc6a1836d02fa15440a69307183d07b6044886d02ee05cc0ba8ce7002e01ec03f8c8d1a8e353c6a1819116ba05f40f68d4a99cf120c2ea85cb19ce4abc289408990da0e4c1cc8d8d1a1202246b98da31b22357c1008d570d5650146e289949b4721b400b8083010a367e6ab81f71aa536460ba88b71a1221b46b986b70eda0e741c984f909f6351c6c88d57054607dc163824f1aa536460ba897d1a9e02ce0c88b8a81133634684876d0166368c04440b387260e641ab821703fe3a14355940501064524556845a811305d445b808b0eda022435b8b58811305d445b808b011234243b6839d07263b4c77780b31d0a07d472c824f058e3ad427d82a2816725f439f86ab280a020c71882690516116c18e8ddb0aea06440594d8d82ea22dc3b6886d1b22367c6d38da31b1a4e4410787ed1b573c242318eee9b4f05d445b8d910eda21b46af87ed090a368e26c86790872169429d4d9f8eda21b433d8085049e01640ea82cd1b3e4f7c2424d9f86e64e426c8c76d10da17541c585cb07260d5c6c8867b010a093c02c82c7059a103c3f386ed0d96144c14584851b2f085c0ff8e849b231db44368d7b1aee35bc9d284d91b1a07cc1058d569b1b53346a94d7b841a085c6a94d779ae6082c72c4d6f8ece1a7c2194d6b8516144a12cc67b04b2075a646c4dd26b121b64368c8d013134263b3866f21b1323600b8047002a17542e5848b093a33fc2854b19a622)) (q (ReplayFast.packedGroup 6 0xe041678860870704cc08642f785ee0e0a773c3e71dcd52ae34e865ca93b0e1c1a754858c2e40ee1c2926885cb0bb4172903b046d0b8e1d582e2a5770f9c3df82979082208209ac2970269490e37b9242912f0f3c37e860325750b8e44b889d11b622e41714861869a077413e42e387020b8c11b454383ba0ca2086c3d30f5a4d8c6c6410382060434430428585b61e742a14283850a04ea13fc28306fa09faa3fc14728fd51ce0879484a1cb083c9064d0d80b2439267ec2bf07ba103267cccfd19f20d946864cfd86b60d7c67e546d87ba0aec206545b8036008c04747a18f421972899c05122655126015801d018d510e028804f062150a622b86ac9e67504479980c8a843005c0925419a5f24f5aa09c31500aa0c4aa08c021002e0322a07c02d003e0312412c0471049502e2fa84ed0b9a15caa03d3d700960c427eac2011fa9500e6c087f71af134de36e8d36a7b7088c05d93da998f04cc0978cc6a7ef19dc37653f395ee20b459b53e1838206fc14f474790ce1d1a3ffd37f0ffd4f7e30892cea7af0c449be81d6847f4dfc11f53d18cf61bb29e6c7ad1029079616987a30f3e07929e2c7f527894f2e48286f0a77f051c0a180329c631fcc71852c98bea4b229ddc5bf095a390209ac0a5026938867108090848317e41df8240a75715242eb4ecf8c2e4a2c76744a99b6e0efc0b985f9127e1bd42548df0a75306f40e183128f870f943e153a58a9a14129cbc6030f5a363429f8133288d3aa63c88ea8a7230f9ca36537d862219fc18a537787ca0d32769c6171da54dd61df811b062e01440c253678102054a9a8d37f10094d3618983a3038a086411c48bb8bd21b5c402453d87ae22ec29e534180f2053299bc119062904461f08110a66b086c11b532390823cba988c05326f10a061eb86fd05014c3e1ef9268a61b17d427253098f461e7c6fa53058c2e4fa2981c20d23394c067e28fab041a3f3297bc84b081d04464228110a5b74b6c8a5940f1fb94b6e96d8203041e44ba977c96112b14b8e1268310a5c33f948d181f522a94b6e7d681f71f854b5e220813900a60972791c3bd03963c8a965c3df081d4b16352871aa57302e405452b7842208540fd91a4a55b01fc9e3529d9d5a4f1a228c4510a191df6295877c8f6f151c3db879f1b3d4a6ea2886d18da2197293ec5c11be140262309008a4d70b4c1a54e2180e638828c7cfe31fca1fdc7ef51898c2e45b2371c6e304b945b60cc807924d1454e1de811b017a06128a7c08f12a201240c2507ba1d235841098d74a0f316ec2df85129eeb3dd483d9078a1d3357474f82171d5d41ee10b907aa1b33a7c73981ff1ab94256227860f0a113c367868fd4a0ff3b8c7a1820d1cdd41be7718f43042e3622836c01901d9342630a87bb1a12208a82ec301074541168d48fd50416450281bc3bd0396046c1884f7383be0d8c7e24f7185a61efc1a64f4f80e6054a7a5c8d3065d3d1e03f92ae9e6f209c2074f338036054a797c7bf1abd3cae3018dc49daf087476b4f2787d249f26edc6e71bb53b5e1f48ed69e4702f412e47c38f86052c1a74ddf8e1e377a78fc12d03313c46a168f109e37252c9fb47af80fe1eba788ce5729021432786cfc103ee40a2784c83d02213b2e16985b311f61fcc7654eff82661eb41974efb906e2cca77bc1531de70b5407983109ddf0b541894eeb87522002773c7c5259d3b5e38992b69da70e3c16a8ecf9d5a49a2765c2d311f60f8c3fa81e49d530714189411387220992088c70f1d510016089800502213b1e30b871301d64fa238cc1c31cd1171e2dd85c687d71c641f54ec38fea08841d145b3877a07343d183128a7b16cc13e40c3818614f275ec83d25b93ad63df8e169d630b0c3be4ead81ce4dda754c6151045038e07480e29d4b05dc16a927c9cf3039473c424182360902750d367002e476a74ec78510bd3a66132876b04b924c649886de9d23045408d803298970f9c16986c3107a312c96e87bf1cba347c38187091abe0d341a78523268600c40a744358bea10d2744d4a703313a16027940a9d031a94636c07f25c930c66368137186139f61cb8389062539e606f80329ceb108ca594e7183324a340a94d9f85ae1e3a42fc85f01612cd6189831500aa075a599cb33166a197266ec6d919b9312e16b879f25dd0fae1f58e17043a03ac6cf8c4b05451b4625586d09cd30b540194e5d8f461fba72cc6c30eed14f62fc818c8953045401944a78a7a15f2113c4a70952089a720c1891c82062a09fd293027e0e8a728c05121d9393602893789c9304cc2be4e41809e032271cc18b0312013c8ed4e35907a356a718c2d7074537e66fc831880bf108c02f4e1d877a3872715c955262e49fa712c02902a5388603884d2886b10d42724e1d84be0bf617e83a29c2f18641f692ce9b3717dc6cd4e13907a4ac2708c52725ed383645c948c9c13014484a4db7877e36da702c5cd09c9380636b94729bfb114c28641e58cba1f040f2834c9bf30e5c13247938f264f523e0c7b90f8219726fac7050e1619722b0c2d30ac137c61df81889bbf14bc3bf4ddb877a0af40e6821d04bd1c1e383870d0cb937561eb94129ba3117c8224dcd893e20926e4c17329551bd600c86f48f071e943c14dc587ae510a6e1c5fd250d24f6343893c80b7019402d4101875e0402439c873206d) (q (ReplayFast.packedGroup 6 0x19e49e5551593da145c4f346798fd61b443b7867901d6186c2d594a329023f0a368c0e701c2185c3f5884b0da2017ca4f91532a2941ee83d8211042a3b52a24d44904b94ade74881889f874adc7e1551d8382097aa8dc67b0de5546649d87b28da3212c9e586d10a56212c30b80e101ce017c3f5949f048254563ee9510a0a71e443fe46d190961fac36887750ede4f2c07580e101ce1f74a4f92b126ea5444322864d03ae4b9496d46d190964f2c33c87eb1096185c07580e101ce017c16192b10da21dec4b792e51f851b4642587db20a64dd4a8841ef92de07ba1cbc6bb0d821f6c3b18b3503860e5c36855098da600ea829c76322ee06be0659509035e145c82991d8835f2dac0d78bdcaa2751645bb550d9caa10e442c867d062d19c6338867506254b5e2ff85aca0c3544c21d4e858ce64fd273ecba3176e0aa45f346798a5e54349b2884b0d861fac3ee84a32a2a0ef433c876b057a37e473e84a509d614241268617062e53a47424e7d883e04e422083130c8e0b5475693ca9bf301646fc4679877a1dec830867925ae04e473e5515aa1a14bc36184a30fba1fac4258a83062e015ca8c9515058554663bd8679088212942848617279521de43b8b43035a2d7243bc87703462d02a8bcb8d034e2d6aa8ac0eb2795544e1df811b00a6061295bd2b72a2607f41098fc4aa274adc7e681f91fd95436425950d293d3ae63218eb8aa1b01f4210950d10961fac3ee951101c24f2aa88c3bf0e320c5418981bd1d21543e2fc84e4aa1b1fac3ee9374aa17395418b50358cf640d24b7c63f12dd006600c801701d954265ed81af16d1541e5ed82ad1755540e30a8e1707da11340cc55018cf210e2a6ec43f00294c0603b91398096024a181c04b28950bf618182fc85ff1fc416982fe9f6f3edca54913903ee083c98054a99f6e085c1009300a2733ebc10191309f6f3edc89c81f304164c0289cd1a503ea3fb27dbd15d227207fc7db549fa9522d9c0d68b4c9bf30ef402980571bf146761cb838906313f0ea4f919b233a085c7e1549fa93e3f741008fd6a93f080c0ff91bea393116c325854ca0a7414c26091c8a8cf01e403d926aa6c3527c0d781a916b94ac69b092b09cd34a4c73483a2a5634ac45d45409933651629e6c3cf28114f2e9e581a703622dfa9e5cb4303522d329c8c5cd0a254d8615682b3171d38960108e24a5630a9c5ca47a18c0a04dc0c9479d8f3a1e828b2d161101245923c5c3851041030e9b092b10c2a030a13ec2a72a01030e1f088210f52347437b87f1178a30345d982af04fa05cc1dd82452a062e240b883d5075e4e445ea82d111ba502410c821b11a20e8c5cf899b279a1e2c07a80c317f222ec3cc8117180109f66068bb3055e2f141f088210f52347437b87f127222f541ad82d1079e077ca0488d5118209f413f8219043603445cf83b929ee0d160ba834503394d869b08bc48e8f1d1c4d75361981e3034a3393cb25562f54168835b07a62ecc37e82af03be4d84603860f29ba2e243039507065204bc5ab54dd87be5372a83c8d3135a54164148dc4a81722d411c53cba8ce3034a058bd516ae0d6c5cf81c7077605cca7782d1173e20a436c94b5070639bc8cb8c012796301aa33d4672815540e1dd8357081d540610d827ca9ff071c15a9090a9fb2a0ca37938509d153ee0e382b522a9502ea0594f6a9f31b6c057823aa9ef2e245b8819f16ad502e5e2940b06d22d5aa05c61728164acc6068c0f178a104c1ef8bb3055e1bf41eb837117aa0b44a7b540b8c2e303ca0592b3178a2f5416883d3054a0f7c6068bb30dfa53de0ef94dca8174acca0582c6848b091414354f59b8a53ce94c8e00a9e34a6440154efa70a46540c254ed8bee062aa73c4a50a4e13929a0d4c129ce1972836c07120da02421a2c3450745331ea7493409863331c61854eb87da3cbca71d49302a50d161a294e2848b357c1dd92cb07da18640cc834122da315c06781730fe2538c1d18135048a0614a4992d0a8b7077c13f93ef065d3d3ea2d8f4ea9d300a401180eca9cf148c01680eca9cb070c0178025029e0d52a71c0f9279b1e2c16f536187a61eb49e693612811495e1d6925685934acc16452578bce495a938d2711b1953861d483591b76537e93d931ca9bb0664934812d01a20ca49f7827e9e3f185c78f526da4da09fa44bc21b112d3a2609b810c85cb184c74442e382de0b8c172817ea9b74acc1634d978bee0f0405e8d96a9b30f7c82154d787a64f32a05c3b92725076e894946f270a076c8ca940a9193232410c88b9047152be1ed94aea9ab09e48d154d38752200aa68c05323b54d7e9af94c8a1d717dc87553218d4e4c82a67c10b2511533610d83ab10b50a1e1dd8286a99712749fd54c9875e201269bc35d05f1338e00c802902510bae45a885b05d608e266ecce30dae3372671cd3719c5531e30b8173252617e449f84a5251a3b3a0f3c4ff03cd531627f8c56a98719ec37554c180560094076432d86ba0cb2a5fc5f50bae13542b95265879e49923c6c78d0a920b7a16dc2db069932962dd8ca4a97b121c048454b8a961e3a697c3d3279a1eb4099936286670f4c6978332a9771f443ee878ea95b0fa407594aca97300a400d80c6a96f00a406354b58f3217940859430a9670d7417a53cd8c064f32a58c3af1c0152be1b8840c90c3) (ReplayFast.packedGroup 6 0x256689e8958aa83118405848578fea1c743a187371ae2215c6bc553f8cca11bc9e4553d80b20e7c1c691751bc6098aa9dc7f71e8552ae3fa87f3084252aaa95c051049a476a6c7c76d2a5500e601b80391b1d54e63fb8f18aa6f114443a4ccf806e1984667553589824c62a99ce831cf639fc0468e8aaa571fd4a95552d8fea1c7438f8d792a57093c9e8552589f235f2a85c58b0f8d541e234846f1dd153b678284631b1152ee6c28f1708c63c02a3fcd591cfe118c73d4c21a6c23082a29c7f50fe606f420f86810cb950a67858ef108c635d2a10c6650cc63bf289cc07522714ebe3128586a75320cca274cfd90960dcc67e53918db21b745fd538987760612000c45f097219a49a4800126314cee178885ea61b0c1c9c253098be24e3a965c3b905821042956c199116d0a5e1f08296a53718341ef8198930712944c1527d893a50728f2c051049a075c31f8c6ca2670c2489951e380e64fea8e7c39907260d2a822d04503fe07cc7e051cb83e6468a728c24d150525761268e5092931304020895d1291470e2148554a38348241fb92529997130411a8ccaa2772d640458bf0a0470eeca764fe19a161e6469d4fb997e2145c5fd4f779eee3ee47f781f31f9d3dde7bb820b03fe44ea7bbd15f03ea469a7bad44b0a253dc696588b697d314745f44ed780465082715c3b72a62103a172c3df05c937e61ed83710815369e1d282b70db2369a1c1c2d10705368e15b83fa9b3f0d641fd49b3843626cc6e24d539b761e64a294d4f87b2064a625c1d303aa005c31f88f693c30dbc7b8497186de312a37ac1730de91e861e887a08f070eec965454b877e1e0a16ec2dd0a9523761ce803b0da60e2c131488d8bca4e22443c3cf11b91e8e9f08d528ed7117c446456780f2159a17ec173060e49f417e4719877e3a4438c83188e0b16340e546e78c8a194c3794683862615c41884679876620022e2c385069d114e2b5930c88a315a418a43978bfe18045c64301a8b22e5216bc5c90ba6143a16ac5c52721072e040845a8043008400b80c4835f1aac32e40dd81ba212c9e54119894a543a06ec6790c2e06bc1de80dd0ea21d74389870b0e0a1d7ca8e811903961fac3ee87d10b3a353c16a81cd2676142c6cf84230cb9072e08c80dd0ebe06bc1de87512a3a1d743ab86170cf2186c3f581cb27064cec285950d08461f743e886831b3e37d20e5c75f077a1d44a8e84212612353c0e68df50f6e16aa08cc5a701ba1d7c3ae87570ea206bc30b86790fd61f743e881192706549208ccd4f039607341de951d0842114c08c8df50602152c092803326a602e41314119877a54746a78315039a54b206ec1af077a185c33c861b1cea4fa43ee87e70fd61f449d480dd0ed61dd4287850d0b9a367c08c82d70b3a542ca9942d7984a16ac34187a282331434228847d0d06088206ec1af077a1f743f593a90c2e19e473a861b1dae0b5c06e87690dce14343d182d50b55037633c8617035e0b5c76b83bd0fba1fac9d487d10fce4fa473a8d4f039a03742ce82d50a261734a998d9f0232088495686ac85ab54aca858397062a0e3c16a953481bb19e430b93e9035e0b5c3ee87eb1a9e39540e687e71dae0ef49d487d1109639d40c7861b2382144c2e68d9f04421a144f08df901ba221c1099428910f3f9c2308fe881bb3f74813902520463ddc7fe9021201609cc3c286670d92105c0358da312d625c49ea8887001e03726fccdf9042a085c23791ba9bf337e410891cb08c6473a6fcd1f708c648024f0d5071bf23dd44f08fdd1fc23f7c7ed8e2b1279278610b91df23ca472c8f091cf23c61e1420b86690d92016c47e89e127a947061de93a90c2e39d43d185aa85af0ef43ee87eb27521f9c73a852f08a2143c3bd94510b9a0b5ca5d4df9a37e47047eb91c3237646f449e93af00b51e8e3db845704411a0e3d18682984b37e421d4683839a1a0a110c65d04424a6a1cbc2d307ca51fc93541af8c2e19e41cb8c252a6e1d443ae87130ebe212c3d287eb2a724e0c458933b2776047c2b581aeaa73167430b939f0102065aa9bcc25072e185c33c93e90f4a16743f387eb2a6e144c28695330eea04649e3807f1f8554de3f587e7072e16743d286790c2e4fa461289952a1654cc28787751f8554d69b38194aa6717342df93baaa17046404093c6a8533f642308fdaa777542c2b9503b8c7e116a612c5a7072d046608c925f278d0e5e30b8679072e1da43a8850f27d212ac3f587dd0de619eca9943978cf2185c1cb930f166b4acc16148778dba41621cbc877072e14bc295876f0eba19e430d87d10b564acc4078b351cae1ebc9664b35877e185ca1493c72776452428943978fd619e4612861720761b043ed8757166a39d416b8396984b1dec612870b2a5e3f0aa99d2692a630e3c1c28312aa5f50b4a5092e4aa5b0b5c6fa552b9cae203c4ca55298052006c064552781ee0492a92c4a30fba04e46a7551d837a5472a91c9bb0362277a33cc7eb0cf21d7c3ab83051f85548696d82fd1d5e3574874c2031ce541ee83d90e8a88710849bcc5c90ba614220d7d2b1035d4d3e1db934ea66f510c9bc4121877a4cdc1898317038604847695337877a039c07081bd03963ab438c93368cf319e46db88779096527a368c61b10ed19e642593cb0cf21dd4368551f90ea093427446799096)))) (q (q (ReplayFast.packedGroup 6 0x1f8401c447b88f6119c2318eec88f735c422f8d66801f10c422e80b71caa003c01c86751ada3ba42368f070fce3c6423d869f0fc2259478a87f71e1d11ee218845d016e395400780391ada51fc3f681ff1d9902de01c847b1a1a117443a93bd016d11ee01c86750862003c22e838d072a04843ea94bb0ef221ec3808f131d4e11ec3f88889115b1f9c78c488990120fe45f3470188ba00e409087790862003c4568537226e1fb4a3f88890e0122b601c87e7072a0e343bc84110d6522262318ea304223b2243dc69922b11de609085d30b82363c4ae84ec8e0335740fc8d608243174c2e084e704b2139205bc38d07361e946444039824210c4007845d285235d47858a831a1a395443a846704520b84257854f1e3a45d42b58db11c1600e4002c17d02ca02dc002888910f5048600784310c76117472a88750b4a048231dd5071ada11846b34121801e10c431d85d3071a0e542e086b30e0249844558121081e1044127824d09da0dcc68641218b920e54934845d0ef222b420f8d0d10ea0dcc3d28120915b174c1c683950b8213b43f588839b1e102a3bcc38d072a093444147018d66003c218863b0ba617241ca85c115061c043bc84ed1c9a49a4455c6d129ed1de63fa838d072a363c9e887698ed21042380c431001e2a0c359845d071a17241ca85c10b9e06f40c4818b127e02eca778307023e075c08a840f0b56191401987d10b2e01fca3f86b5840608046b046b3871a17241ca85c1037a18f40c49261031624fc05d94ef03ae0454322803322da199e9e58b5717c606945c4463da93e2d5c5f181ab16e118ee9998d7108d23c1a044c0891de1040e01b8e54811339ec0fe8ea2801f11740079301020500461cf838d03a6076433d8262801f003c030845d01123bc472a8875027a124c01b8f350022199c2b48f3a827b01840de8681016b06bc046ce8703f63aba01bc5d30b82124c72884ea80230224030800f1de21a0422e813d1b6200dca2986a31e72023479a86c9150606f40d78e87036e172421085c10fea174c1d093211e7e21d42a78e55095e1a1468682e1045215a479d87850f3625ec4bf894b10f2004405a4089801e117423886b50d6e08543598217040602247768ea31d9239ec6c787d90fca1cfca0289951dea3c0477e8269051a0c742ba87851df21ecc36489971311022621084430fea174c1d085c90b8206f402c8a830d023434a298e5510ea08a40d7932105c21a8c257854f2a6639dc74a8e8f16064f9474989630f0a022231cc7330fd63d62217c6c90e3e1b7a0cecef51b1e3a8a081c00f00c211746ba8d671a1a21d408186630f4a3602081c00f1ace514c3518d7d037a1a040d78d5908ba21d42a78e55095e34341708a83045201846ba842f0c7218ec0818d710e5215a46c0879b12fe258436f819c820710bc31d800f1ace06f434081af1ab2117443a854f1a1a0b840308d750206258c4c082010f3635841848d80885f06f40078d670d0206bc6ac94530d4635f42e484210b821fd42e983a1264236140308d75036e117443a854f28a61a1468682e10ad236043c2879b12f6252c364819d9af207f42498d5c8207514c3518d7d1caa12bc54182290d0201846ba839f071a023409e82631af254b49f2400f837a1fcc3fa84210206197435186850b9217042e983a1264206bc007846b08de199420b845d260235c46ac8d851afa13ec6a48279033a06dca968d8f1af21b24380896b27aa1e146c082010fca35820f5cd59033b07f46ae4103801e11ac237845d00ce4c046b840b39da2080474140678cfe19ec3328417072a0e6c27d806700ba020404180771aa235646bc8d811a921a3427c8d7d0d9209e40598d850fb20d2c35340b3836e1e14193863d085e0782033c63f09f619fc33d8665082e109c2e9838d0b82173c22d84f90166012c02a805103a235e46c08d491afa35342b9818d1a8a13b4382858b0d0e1b242a884c1013a35446c28c971a062c5c0338785020618f2059c63f09f213ec33d84270ba617241ca85c1260235e46a48d7d0e0a1c7c6a8819d0166351427684c103d502ce31f84fb260235243828d51072a17240ce84f9071a02cc295853103221de40658c21049a4b2c441c7eb08151de631f845b0b161c1433d838d0b8206246c28d5100c20e541cd87791ac20d3c6164779860e074c12687eb0ef102ce0598d50812f500c6c4400f80c2117400793011ae901860de86752955003e236841708ba3c74aa287e51e7619ac031800f1c661f6479f94051d0e0c9c1cf85c9072a13e427d8f39054637740ce8096801f1f641ca839b063a0d544ca84fb09f215d479c81bd035e19ec79a86c90fb23cfc3478ddd0e7e09a471987e51e761e140078d0f126d003e79f8f390d1e377439f82691c66018400780d92a32220a031c7d91e7e1f9479d87850cd6105c04091490b1a25f49cf868509f63a1c79c8ddd036e018c13c9547063a078445588ad27aa4e743648f3504b228b46d855478b920e549348150aa8b117476a954322921aaca8555439daa0e541cd8aad2a1707fc74346a78fe61fc4353950a955b50145568994a6773cec7788f3f1c161e1499d481f807a207a0d7c7f50fe610840d75191808203c22c7c58f232101b60368c488dab1b5400393d488a321d42b58450a3231fcc3f886a906921f1a89ec0552321) (q (ReplayFast.packedGroup 6 0x3c7a18f591e0a19940218f53006a3b1439b86b912aa4c5c27f8c4900d637a201ac0431ea61fd43f880350c7e1c6c1468e9b0406425c6c44035801e00d47048dbf098203c44789317128e38fc02e84311e8e3a6a218c2030607419c6c4405d8fea1fcc00f804b268636241018e9a806b00d402081d7049a36fa021c665001e1fd412c867b0dd64f446df84af0452010498c88f510f208cc27f8de880170c0c00580430e561c7c3938ec51b1e3d4a021c09700ba18fc181800b0d261ea400785c10fe2173c02194210fde1ae44ab92a903a215cc21888091a6234ec2d48c711a7a20e469083731a163f840858e1488633d7c78295411c35074602a91568087110c04b805d0c7e0c0c00587a90dee1ab4349800f0fea0ce43f281d11e0a386c33280430d72255c4aa92a9262e4c644a384af1c7e1bac03f8f53098236fc93e906e83a3003c1c683950fe2202469885a91a7a20e42078d208017209c18187a90dee025c221805d0d5a1a4c28a800f0ba617241ca85c10fe218a43ee88510fd6508421881d108961ae44aa9317128e49fc0058d2d1a62177c405861f1282228c6a78cbf261e0664145853b23ca13b2005c69328421ae44aa8419093a1c843648793042e002c76f47938d921a4ca1086b912aa10646c0800b8f0a002c4a547219db2085c6bc444b871a0e5420541d18e3e0742181c7a90dee025c221805d0d5a18fc3498419001e3bc418187dd0fd63b5499d805503ae112c12c8d8f1b623abc4408ddd00f611fc83d444b8fd61fc43148851071a0e542058f350fd63b5477885d30b82425c1268d751b6213b40b584c116a110c61c6839511050c0e3f88f4310120c0c79d866b08623cd46c78eaf0e5e3042218c8090d921c843d843039e86202400787f106721f947058ed50606363c79a87211a6212746ba816918e10c0e76a8f43071a0e543f88eaf081a1cbc1fa8d2080bb025c00787f50fe61fc40de805d0cba148c22587e508621f747a1880906062c5479a849d0f2510c63498419001e1fc43fc866108611fe63f28097112641ec3fc89629127007c23f444b837a1fcc3fa865d003e07642918693012e106400787f1089650842188893128a11fc4b1c7931af125163f8800f08321a4ca10843105c20c1c4a28b11167e127440487eb1b112516007896291271fc400784190d26508421882e111260c1c4a2896383a21cac6c78df71d463a7475d49458fe22cfc10188090fd60dbc47b8e9a88631c7c21885a11621224e04b808720f61fe66c787ab842e3b62225c01f03b20b840eb800f1de23cec3c2885f1c160c1c23f8d7508963cd43c9cd8f20f511fe24e8094889700c400f800f071a1704043844b1622169c83d8125049a062a225c6d30ba617043928eaf049a13b405b405d8f52025c00781bd0cbe191433d867f00ba074438f87211de23d0c3f58ed52676015484b8d75007a11fc22588fc88ff1a4c89a896288974aa436b931883a3025c79a872b0e4e3acc7a987eb1db2085c84b952c80bb025c33f867b0c8a197c349800f071a17040de805d1e6a3bd47a686b912ae255495493172a82251c93f8e0f1c6e378402a80f300f200cc04f8db5008246042a7818b25f1017604b867f0cbe1a4c20c800f0d9201747788efd0d721e144ab895527aa4c5c0db8b0d128e49fc73d849d1c52374c8ad8c6d051641ea02ec6c9012e19fc322865f0d261ea428a84430832003c1c685c90fe20e6c2e781bd08fe15d42cb87ab104e18a43f585a10b3a2c346988d291a5a202c2f2861f1286266c6dd8d0103a207349be941919aa1b7433c8d250f261bd447e8e9100ba112a3d5c12d0f521fc42d0859d0b3e1fbc6988d291a5a31841ab915b101620242f2861f1d363d0c7af894504061544449816c88ff1b2433f86450cbe1a4c3d480970a2a106400781bd0f56350479d87850f62202c40688091e8618a43f58ed5267601544b188fd27aa06e40dd8b310ff21fec23f861e92c71ea41ca839b128e49fc7198ddd00f203cc9b881531cf24b941a647b18f0a1fc459d93d50fee31c44c38f430f621fac1b18ed48f571b2434984190fe21ae44aa931712d2251c93f800b12961e1471e8de700f2258c3d58d310dfe12741348d8125ca25961018e9292c734ac471849d1b01002e34986b912aa4c5c0058c48926f050498c44318e3e1b244da8b3f165a1eac78d430390121c8459f40978936025a05bc6d713d9025e04b86750886003c2e985c910f602dc18187730a261fc421880eb116d22264048068886344ec5d586fd17e50c0e33a887b001e0e7c1ca8303226e0a7c2188baa8e0343643f48ec488631fc45f986fd17e10c0e35d8675001e1fd43f981bd13ce197205bc0970cea21ec77c803d00ca003c0de88b7016e3adc6c787731a463d24342866925664d2416388fd049a4aa4a9a8db8816f1fd43f989e703f6197434f8e8e812f02dc33a80970c6e1d946c785271aba19d4007839f072a1fc443d91371afa356414f827119da33ac0fc88291ac21fa46c44097812e02de33a84430ba6172424f887b0606144a04bc7e10fce025a01cc8091af9003e22e8431007219d405b8e55001e11ec3f394ed0e0218dc6bc87f70fc2360231bc7f50c6d1c06218845d016e3954007803908f61f9ca7686750fea118c3808efd126e1bac44449378eca22263fb8ef48e03) (ReplayFast.packedGroup 6 0x80c73d830526f118be025894e8b1f01ac624456d860a142a29cc69926f105569a19378812f1fd43f981bd0cea197434d86bd0dd601a2036c6650cd63cea02dc24d02a9010e0209534806b1bac3a793788017002c021849d006a14e4331868b0f22016c04b800f0fde41bc83d8d8f0e421ccc35c8955262e15b46b082011ab2163c0368d508adb14e400780651891002e29c805b001615b2021c53900b6002c021856d8fa23b8410b86311b09010e01a85390f22016c00580970ada1fbc00785c9072a085c10092ad0b1e010c6ac456d872a003c2e48ee1255a163c021862e8a7300d402d800b012e3cfc3e88f430ada363c3fb8f34806b002c04b80351e761f3479f403580b600d402d800b0a721f347704539842e18c43e68d84806b3b7c10b82011b0200d4749405b80161f9402d87d91eb5016e00587d9012e3cfc02d86311b0a085475f8d8f0fee01a2225c73300b71fac7b04039a8421a2c9d8400b80b600e4005871d0d26025c20c800f0fca12743a0844b1aea360433286b912ae255495493172a82251c6a68d5103a244f42a786d48897002c01c805b0e8214e43498097001e112c0e88307232a197c33d86ff0ff2255c4aa92a9262e4f244a3854f227a38dc6678d93049a085471146ff860e46543f286930f52110c00785c9072a173c79d87850dfe165c71989470aee240449d87eb0f66066496593cb1861112e005803900b61d043f28693012e003c3c98f3b1c161e1405888f1262e251c4718e330aea1fac42f8f4305c21fdc79a867b08960764743801b002e0cf40a9479380ca1a4c007866511e61fe23a0c7e5012e3bc424e8d671dfa1fac78287f71dea363c39dc2151d451bfe2d3913c80b700e4005871d0d26025c00785c10b9e1f9402d8ef11dfa508435c8955262e251c71480431ace238c37f857303a219ec77a87f70fd63c1237fc0431ace003c1c685c10fe244f46ff818902ca49e46318c530f5a0dc4627405b8fca1a4c00786ff00861cec33287410a9e44f43c98d810ff2255498b805a8ff31c743d8c00f0d71016e349805a8f27199438e86930aa21ae44aa931700b635323a0c73b0e3a1bfc02187e50d26106400785c10b9e1b540e8857317d51b56007863f0cf6456c21589651b0110ae33287850d72255c954953f230210ac36a8d788e77025c37f80430fca1a4c20c800f0b82173c79d8d750cd61e1439d88f10e822fac2b981d10c7e19ec8ad8f351d0e06dc4a586c91e721d74a9d47418a9e154489e8e0a8e7719ac00780b12792382c2a7913c8dff003c356c5c9072a4ab202ed3b1128d00e601c800b00ba1c7404b856d0eea1d843568f388adb003c2e483950ada41ea356c0971e863b5434988090dfe010c6ba907b03fe1ab474346ff9daa1ea422185c9072a1fc41cd85cf1c66165c1a785770646344a356c0971b1e3cd4334803d001e016c47e88ff255225b498c86ff098209a48f28db080730174005871d0d26025c007866500721ab435c895712aa4aa498b8969128e389c0218d6120f600f41018d8f0ec203c473b8ed91dba130437f8da104d24792356c097071a0e543f882170c6241ec3ba8d89081e0fdc5f340398d5a085c318907b0eea1d8401c8d888d5b199438e8693001e1ab477188090d723b744aa8761262e41ec4a380431c4d1ab63ba8e9f20f607f424e91391ced18c600785c9072a15b624e856c80bb025c7788ec9042e08046b38e7b006b127489c400b806a1fac02e86ad006a002c1c683950fe21d0439d862910a2102c21886308c5f18bc73b4741801e17241ca856d80864ab202ec6ad006a002c3d480970886003c2e483950736173c79c87eb1daa01740218e330b2e0d3c2b646ad806a002c04b849d0fd61ab479c805d9aea3b5402e950a8d5b00d43f5849d0016025c356805d0e7735f435ac2171db91ab601a87eb093a18c635a8d59042e39da317c2031ac10176218907a806b002c04b803500ba3bc479c862f1e6a1ab475784310e7612746ba86311d0e07fc76a473b9e6a1cec00785d30b821fc441486d90dae335c693824d09d91cee007838d072a1fc4698882d0fee345479d87e5081d1ab604b8ef10c5e3cd400787f50fe61cec3568e870e822c449a187f70cfe3cea3a0c7f10a5a30444158c0c8d5b025c0fc8ed50c631f943fb8f3a8c5f003c3fa82590cf6363c37593d11b6212bc11480410c5e4c6447a844b10f23a1c11983051bb918be007866b1e761f9476a862f1c66010c83d444b9b1e3abc00788f1262e251c0fd8e33008635d202ec03500161a4c00787f500ba3be4332844b1e92096433d8d8f0dd636e475b84af00821d0449b444b8cca1a4c00787330d72255498b89471c76010c02d8d7c80bb1a4c00784ff0f2623f448192a912b61ab402e87410d721984318405d89fe1e4c481895b0d26003c02e844b0d72080c399909703391ab600787f504b219ec6c786eb0d5a12bc3a08d9d23223a8a3c9c00f128e3124032806b1a92010c6e046319bc23bd403586650c611ab600787f50fe2096433d86eb257e149c698882b1a59112e00787f500ba112c7518dcb00d6312447e89032552256c35c87331d66096433d86eb1b3a12bc8c8444b801e363c2188dc71d1601ac399863088631fd43f8828d258906766bc8d8f1ab9017633286610339010e025849d262900d60058693012e))) (q (ReplayFast.packedGroup 6 0x3ca400882291dda199469f800f00da3a0ca028083063a0cfc79687850d12001c79292af1d561cdc35c8955130a1ecc2ba939f091608546b840078d121e1433284170d921c7c49e938712ae2554406880b0a224aa49ea8985085e06e400381bb0f6612dc25f87fb05324602036c0011e0e00d479480111dda01b40e780611e3a080c8388d7080db018478e868d036e199420b8421001e1fd42e987f3074217242e081bd2642074432e8f2d1c0e1a8c3c280b124c63c9201ac0011e0e018478e81bd0cfe06bc3f280b28023000478380611e3a048400780111b5a00e4790803505fa3ca201aceed0cca010c9548957006a3b4449e8f2500bb084c10b82011d5635c4a0a8e8280731fd4a8d40358fee1fac798401180023c1c0308f1d1dda003c12c8051270a3c840eb82e10cfe3ca400883071c0e217c00587850e663cb43e98f308023000478380611e3a0484130400b8cca02c442f92a90c6a0352000c00f0886002c0908035000200e478e868b0cca01b479480111e42017404b8dad270a09841838e072a824aa44ab83f51d561cdc35c43f58886174c2e4852484c33b4410b82131ae2016c75540978016048401a800100723c74221806d1e52004402e8f210cca1a2c00785d30b92010c9548957012e46541838ed104023a0c49e856d1e49025e33280432552255c2608f290b82173c70385730aa2336436c86b88023003c12c867b0daa3aac10a821303fa35c47688e83009611240e880111e5a0984703405d845200d4005800100723c74332800f1e42017479286c90e3e025c6d684c11262010a04bc001001600e478e8051049a3aac10a81fd1ae2223c741405d8002002c790803500723c74332868b001e025c6d6824d1d56085410981fd0e6e35c47688e8308921a94796915b00ba38ba04bc00100163c84114803500723c743328443001e174c2e480410982010c47a856d10f23a0c1018d710c5e08cc6ec406d8cca003c2e985c90cfe025c75586d51c123c846d684c1008623d44b082fd045210bc792856d1d06080c100806c85fb19fc0eb8c3900963b44131c2171ae1025e10a821300db35c420a8ed080731f840058001001e048433a803900063c9436a8eab04b236b44408dd90fea1bac3b187f3037a01b434f807b11ee197400f81d906de3cc4755838d072a0bf2036c00100163ca409086750072000c79287f50dd61d8c79886d51d561b4c01a800f073e0e542e087f10b9e3a0c14f827103f23b442238e070ae615446788ce91596202404b40398016110c9bc800100163c8433a8443001e1fd41cf87f3071a0e540de86990cba007c87680390eb61d5c75582631e6201b417eced1081a0fd43618af280db000400591330fee3ca201cc7f50fe61a6429185d30b921fc438d850b060a0a447418eab03f6023c6b84001806a002c0908443001e1fd42e987f30b921fc40de8793000219d434c85230cba007c876800300721c6c2858305052201b47598e8b03f6023c6bc406d897227b201cc39f071a1d6c13180390972220a01cc75b1d661bfc1828e8b03f625446bc40038fea23e2000c035000212e425d80031e6a09646d8400380061e4c01a8001097212ec036871d0016048400786d51e6a36d4704952b0cfe378401c858e80db002c09084430ba617243358f351b6a149448140018f2600d400581210886003c000866b00da3cd417e86931d5e1cf4692862f09450bf63358f350cd2003c2188e870dfe54ac4458db080db000400581210886003c0368d250946012c4a7874080db1e4c00080030862002c090866b0886174c2e487351d16080c6bc862f0a15000e00589010f2500063c9800b024201b400082590daa36c447e88f31b15000638e8793006a003c17e875f126e3cd475780011bba0c1474381fb0c5e35d2000c66900d614843b58919122e000c28892a9262e21f400080d90c660a9c36f49378f260bf43af89038016240622185d30b92142c479c30511e639cc10a862f1ab123ce10181fd0c5e357217ec06d0f26002c09084430ba617243c0856d11e623f417e952b1b32080c3178d4485fb0e7c1ca8dc71b1608041268dcf270a0bf406548fd8886174c2e48c9491e7110c2e985c91b621496028824d23b6142a036c71d0f2600d40058443001e174c2e4806d0ada149479a8e870cd2222e44580428a4b00d400788fc80db00d438e88f300821e4c0058121001e19ec36a875111fa3abc7a1806d1bba0c14743406d806a002c090800f0b821fc42e781fb03f235d476a841503a201b479d85731c164c642a888f51a66246c415852491fb1a2c3328aa091e701ac6e848e39bba372c0fe8dc69127174c2e4856c91071b0c583466b8fea530a130c2e11d3900d6005812108861fd43358ef10cea098401a8ef484c319ac778800b1dda110c3fa85d30b921fc4130871d0e461cf477c8ea30ff31a6438d82910a15098613087938886002c9bc42618e821b4c3358ef10cea002c77681210fea0e7c3f9838d037a1a6432e801f03ae09846d28263097a1d6c58f42618cd63bc433a87f30fea1a641828e7b0a46382475181fb04c2359a3a0c00b0dff110c349c5d326d919ae0058eed0242003c345866b1ba6163c481895b0d263a8c36a94411de91b563fa867b049e1bca349c00f042608543a18ec91ace1054a1086b88cd7002c221862f1ace) (q (ReplayFast.packedGroup 6 0x1b5405a403983f63a1a01ac00b007a001c33292ff2552255c000800b000e1454090800f0006085c10186d51db23a2c3ec8083255e01a47a486890e521ae2001c0030002018400581bd1d5e3acc101867b035e39ca001c00100c2108400580070a2a04843f981bd042a07ec79a8e870cd600e435594508003002c0038515024200040018f0b006a3c3c36a81b8806b000477480031e16001c28a800b001e174c2e4881f2552080c4ab8e7f0ada24f4789400380160004774803d000e1454090800f037a19d40018f0f0cd212e498c88f512c200d411480431e26010439c88ac80871c8c9f2403580023ba400380031e1e12e4005803d001e19a498c88f10cea105c3fa87f3037a45fc876801f0cba1a7c0338e7f1e2a07fc1848ecc8017001c28a81210002003c0de800b0cea0184774803500063c3c25c937900831fd43f986990cba220c58f4003800201847748675000e1454090800f0fea1fcc3f881bd04b219ac0018da90ec63c4c25d8f191106197434d86bd19ee3c5a01ac0010016018401a8ea7000e1454090871d0e7a19ac7874035801600040308d6d22d208a47748675000e1454090800f0fea174c2e487f1037a1b547048f0f1b5219a425c804311ea258401a871d0e461fe478940358fea1fcc9f28f130d321d6c58f865c8017001c000800f00163ba46b68f0b006a3c3c25c8735008236a42c4936a8083010400385150242016a020c0011e163a9c0e780070a2a4de40038515112500d60008ee90cca001c28a8121001e096436a866b007236a4753871d0452010425d936b11ea4aa443c89570466375c0e783051e261a1c35c400b800e145409081bd001600d40258d790cf61b540d781ea80db07f46ac404b8096003c2e4839509164c54956403580161084003851502421fd41cf87f3072a06f479a8ef104b219ec36a8db1035e197475784bb1d0e1a8c79c829f04e22eb2005c00b0069018e957805185160b5a01ac035000e003c6ba8d7d1ace1cd425c805112b25102028cd750d1a1a246ac8d8501064abc4af907a806b001c007800b1aea359c34380511aba018c6a2803526d5018e00386f70a2a0484a9582d680a3001c0058d670972105c6ba86870cc21c8c37b86d308421454090800f073e0e541cd85cf054a02cc4a4877b19de3514031829f00a241ec03e897d12be1e8c3f280fd1b0a3604183842b0f323412031c2a50dee0e7c1ca82a10e7e33bc13988e2806b4aa401a405d927a4bbc217403592ae5102005c48b2601001e0008007006a002c02e80971e15017633a80611ada127c43d81bb1e25002e01a80070016000402e8f0b00c61f9478a87f70fd23c62033c6850d321a6c34f8f131e2e39fc3648785036e252a031c00100c61afc0008ecd001606f43f987f50cea19740008ee904223a9c3bc8e091b5213044f640639d9a018c69182111d4d018e766869f03fe39fa02ec035000e01840318ed503fe01747434063800e018401a8ef100c2003c2e483950906018c956405d8d56120c8a49542806b00d4003805d0002019c3188d6c80cf01b4a92405d800e002c000805d00ce1f9478a87eb2a71019e000821280bb00d4003800b001e01743f284f91eaa18e4330806704063a3a033d405063a0cfc7ab86890f0a1ae44aa898509061ecc2ba899480bb00d400384f90d6900d600386af006a07e402e907b000e00d402e814103f21a1c005871f00ce02c49548483042e002c330800f0b920e54764803d008603c46d084af2a56355a058c6870e3e1b244b58203042e0bf473b40678016198400780d51ace002c330800f2552010c6a280671c1101760a081f90d0e002c38f86c90cc2003c130895712aa4aa44b4805d0fca0bf414c8d671b02010c0588d45049a353217ed3ed0e7d0a663f292a90016198400782031cf63a4c02180b11b3237cc126c24d261901766ae805d21d1098600586610f6105060fc868700161c7c3308001001e3ba47538d6d0426050400780431b52093489993851e2a0c1c0588e028427085c76641f980da12740ddc04b0dee174c2e48f74806b001c01a806d037608546b341bb800e00d4343800b0e3e19840078949037608546a291331b02050400780b11a9a0744033c48300cd06ee15286af20f502ce13482710e7e356201ac0010016003c3308ee9129236a40fe82151cfe35b403a927c8017000400780351dd23c3c33d8d8f1d4e02cc78581bb1ada012c0ec82e103f23c4c39582131d9a10541838f150016380a0fcc1bb1ada40d411482591b5201040598f0b1b1e3a9c00787530cd612bc07888f510f208cc6eb8305039f07f473f41bb81663c2c6c781b9842a3a9a059cd8f1d4e19ec31b8765016635b40fd8e7f0a4e44da059cea7001e0e7c1ca804b093e373443d8e7f1e260a7c1388ceb0e5e07e478c87e91d9900d60de8061006a3cd433d8d8f035e3abc74381fb012f01b46ba4035806a363c0368d79001e1c841018e8b09061aac8ad86ac806b0e7c1ca8035012e39cc101806d0339025e0fe82151ab201b6243930080bb0e7c1ca8035a57a1cfa003c001037a048478380611e3a001c790867b0daa06bc008ceab03fa3a0a003c0111dda000478380611e3a199400780071da200d4792893d12ae4aa40218dad049a084c7554035800e3b440008f0700c2017478e400780023c1c0308f1d006a) (ReplayFast.packedGroup 6 0x47bc0f891b8846705cc2fc928a84270f7c76742118fda3fba0fcc7e10fca3fb20f5c36d208d06761db819c839f00c4013834127b906ee70086d71342244c26341b985a60f9c6b941b7a2a244fc0fd8fbc835f0ebc9488dba833b0b4c1b6831482ab0b4c1b6814187b60d2a09ec9c113fe04e60d689ba82070f7ca3a40d583be46ba05ac0b5251605cc0ba828f0b4a107c781817302ea00c400f81251c3215445478a5b033e28a205ac41f1e0a00041c6839b0062007c05a854f0aa2386c0948313000239bc326802701a902d620f80011cde009c00f8425016a15cc2d3810302422b641778ee30fda3d0c10780951b1104862108f19083e009c00f809129d9040e0008e6f071a0e6c18987ed27f603c67a1820f1b1102d60008e6f071a0e6c3268027016a2b7418980d586de1fb47a188f703ee3a6a05ac0011cde00c400f82e105e604a470d40b3884610947ae8f5f0bad02c61f389e0812f17fc9d4408da5da187a037cb071622194c3228423084a1bac36b80090022175c0378b148113009c00f93590029021e0b985f30021020e93086ec80df20a47a9406d8002397c79a82091d65019e0338b1f0dba2aea033c6d70db22aba032c3df0c81018e1ee933080c30ee4a06405f8c2a0a5a02ec6530c9a191432b805b166620a459c405b906a20ac59f405989ba095406440518be25292025c6c91261010e304805e808318242eb403f804e007c04a403d88de402201cc3b719f900de3138623251500d61db841080231fc4305928a801f069c0d18c2280170eec2db400787661b642ef8802800b0eec6cd4003855e4fc2000c0011a1a0e341cd80050006123c22840038016000c0038f1c801700140008d0d071a0e6c24a93bd2a6d001e001800b000e3ca2005c00500063b4400093a704c5001e357800500023434340838d07361e4418a856b02724c9c01b907a800b000c00094530d0a3434340841f001e1fd43f98309000e4d0c002800b1e523c943318011127a1ae4790872b09263aaa008c00b0006000468683091e520014a2980070d523cb433187850d020b844ab93570f36153c09c9327006e35c410a8eaa8017000400387f5083e1fcc34093431a1a0c2402c8de30fd6002c7a48f590fee3d52005c001091e395425780591bc60014a2980070d521a145418229001e002c034844b0cc210bc97786b88017003c0008d0d061201646f1848f0fd639542578005150608a43f8800b1ebe3d4c331805c801720245f940058002514c003869f00062a0c002953d1e39001e001800128a62a0c003953d0016014478e400b8006000454180072a7a0042003c0011a1a0c2415287ed000a001c24787eb001602646c4819d0fee3602005c0010fda001424980410002343418487eb00163a6c3fb8e9280171fb41018004800f00040018e830206125c1018d70800b00046868a831ca21a040e8800305c208a478e8e0b1b62123c318803f1caa21d46ba84af0a9e0012001c0012772000c0008007001600d401c8061027a124c79a40398002514c7878f0b09261a7c75381fb1cfd00d60058001000e000c01a8f0f092606e201ac515000200d40de80010d0206bc357804b0017000400380030d0206f46bc8d6d0926018403140078a2a000401e84430a2a1fd4000841f0fe61a040aa800128a61a0402180071aba215c3988d750d3235f2003c04300161d0c3988007000200e4a29400b80860004a298d0d00b6002c757405b8d323adc396870080870004007804300b63abc739806f11fe246c033852080b70004a29804300b6019401cc69900710196032800128a61a1400781fb1d0e3a3c9a488ff12362c04033c4af092a395202dc4430a2a14e46ba404b80163432021c6af0002343400581ea8007145400094530d02174c2e481bd0006010c02d804b1aea357403185090d4a01b2031cd5d1aea06bc036404b8a2a012c00080590ba617244a7850a80b7000428a945300a3018429c40438002145401ec0370272169c081403588fa040a003ceb703f63a3a001c5150002000c00380370b4e04e2003c0350002514c6868003092a001c352800a806b0004a2980070d4a000c24a808c8017021c1cf83a1072a41ec10a9520800f0004001847d0a2a4de2001c00110ea1694000838d10ea15a4686839b0ba61b4c28a8e5508a60c541b986b28003001c28a8001006a1cfc0418063037a000401a81af0cbe000c030800b000e003c0218ef11d5e00f425c93190e7a1622021c1bd000200d40d7865f280a000c030800b010e001c00787350086207c9548957042a41ec19f8ebf0d121ae2021c73b001500d6005800100c200d40468203042a39ca01ac003000201840058007001e00d47788e87007a19a425c931911ea246c0ff8ed50fe2147c290861b0e3a1ce47a1840910a100d60058035040639ea01ac0070006002c007881f2552255c10182171cee510434487d91d29000e0008061001600d479a80030083080c7454003806a00040208f4901064abc0014041800600d4003800100823a2c39f86f70a2a0142020c0350002018479a8203001500d601a800100c2001c28a8121037a096433d86d5035e010425d8db11b3a07f46cc4041837a000433d81af000e145409086d500c2022201ac0070a2a048401a8ef50daa000a01ac00100c2002c0038515024206f401a8f350cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c211841f05fa170436984ed281e0e3401383f527f606221fac41f05fa021c210845315521b642958b1085fb0fd4043803f0ca61914210801f083e1bcc21582fd081a14bca258453160e1b74554440d871a0e5420642fd871a0e5417e840d8ede1dcc3f6840c85fb107c77a84211e1e1fc401f89ff1e6a118403687751ea614bc17e447b803e00b4064442b8ca6191437980010fe201740338e5f1ea61f9c3f58f35041a3b621fac5c9006e39d2044c09308a5021e01b9442807f00dc2108423007e188c314850881070e7c249403f806e1084211803f0c4a412a037c46508e23fe201fc03f0a62010a028c47b1e0e35b42368ee8807f00c4013859f0086188401f817525364a2c0a9838d272500fe0218621010616a401f859f00de014401b84cb0062009c0a788b707ea021c9459307105228f2043c421083e0e541c684530fda103a041c0430b4a16a432286570c4200fc05987e10fca1e9c04183b71ee1020e210841f08a64a2c4398f40808700dc021406f80a200c400f85a5024901463298645271e014404186ea80a34e3c8bc8173006e132c2108027003e107c016806f07ba4aaca2f80c90fca01443f6847f0c4214cc94580b308a62c444148b1480df4e3c1dd818902e600dc21080270846107c01680430c12144c294852d251603b403793fb0f061fb42294037810e27fc04485f302e610ac9458037271e021c4ff80890be60e340c58001073e00dc00f802d0eba1d7c3a8825f00a20322263c8490c5512561e694228857021c30489fe819b179429f810b1aa502d61f28198816702d40594089810e27fc04485f1006e14dc0288751271d02262288089019a27b2044c037010e27fc42786250c421d84044928b072a0e3420840cd806e021c4ff8451109e009c01680cd25564b2c1ef80ed098d075e10381f104123f32066c03708a2194c32280270de613743ad92af003e19140eb86530de600b4066841f0856273436e849489bb00dc04389ff109e1e043ad87ed25cd114622889de898f1084211933c897f44c48a181fb1f5d12de8cd81f7237d125624a84b703ee45bc25d904c896f48ac25d905a892b46ac25d905088a327040d589ba88572704016801f018e27b43298645139a1bcc057887686130f7c0ba8645003e114410e825f1c3a0762131c84b0015021e21286f70612098c2ff8037010e27b438989d107ae204c4d5899b0856277c1ef9459139a123e42592ca84c7098c01b41eb876e07aa242c41107be1092225d155232607f48a04447a7b236ea131c26314150c2601b82630611021e01b8263010e0c264158a0a85fb20ac58a4087810e00dc211841f02720bf42fc83092a1e139c3a8875523ba49341048259002510560eb8012861314ac01b40878846107c28a80872a1e04e609c89c0810f187404380370dd21b4c1318a0b061226ac4cd85df10060ecc20a8a6e861317fc01b86f728f6204c1eb871314e5073ea78947a810f04e401b87550ea21ba43698263010e0a1c0e7822f905620e457f41cf806e1b4c3748139010e1d443aa8287045e177c0e78802845f145420f8423006e1b4c3748139010e17e427380ab0ea21d5414382631332268493388b9045e2afc57f948d1d8e2b52117c0370dee17fc40983cd07ae1c4c56341cf87520ecc5534087806e098c37b8a6b148a17fc41585df07661c4c4018a4913320f5ca114037839e0c243f88031004e112c305808702ea0fb40cc803729d5021e28a822f00a2021c1fa8485088e295a242c51500a212142238a88890b1454028819f144a111e28c849487eb299454c819f14690b5e41f862a845f194c32286d30dd617c401d8010839f0c241fa81cf088e021c11741cf86120fb430c81cf0062009c16b41cf890a073c1848819091e189c223448f8fe24a2c00480670846107c2728629088d12160e786530c8a1bb21fac48f090a073c18486530c8a1bb4a0787f10846107c21889ff0c1612dc1fa928b09da019c00443f58c4a0fd225bc031004e53ac94d448f90820c22242c309010e111a0e7ca050612112c0e788470c2a0f8441083b9278510b64398484839f18543f886530c8a10b401b80110be2189437583f507da357c0cc81cf13be02dc8e0448787724ba2225c9ff08620c26329864d0e36123c184844b138e121c24fc41513fd121e22589c7084200c4013801f083e18242f880510b52167c36989bb13ce02444fb814f026200ec945847b1c590c2632686530e36123c2258487093e009c00f85a90122279c50289ed0a320c2224fc64d0c8a215424ac5a9116d124e000825e891f1934329871b09fa121c29685290c4a18a432686450842107c037848f251600fc3628452891f194c32286eb001210b49558066890b36ac242448793fe1934329871b09074acc21244538c7650a2228c001073e0e3415d825e88971084211861701d6142a031c2bb00c510be2178a0488930eec205444793fe10c60188027084a18641f6952310820b5a217c51b13d910ae0d889ba884b271c20ac1a713750fd630a8421004e108c01693290a110e867dc851b17d10c26210841f06124884230833f88d23fea131c83d04c50c26210841f242a00f491942fd8846107c3ac874f2a1d098e30a826285af53ac0cc429990723baa131d48b0842009c211802d0e1e144c6ad80ec84c30fb4a49424da332) (ReplayFast.packedGroup 6 0x4a6c2c78dae8c670baca6446318c16211c1f088208c5f18340d9801103310c8e38b871503910c7e191831f23410c8687e832121e1189e00e802520d1163e04f804f002116269348385031515ce3df8d7e8adf1b2c35181c88adb1fc41f6928c824314a40b984a50c1217c42d4859f00ea04842eb81b327064f1c07d83e526cd159e29f85fd0af514e61cd838d00020c443d3429b928e15dc9e9401180220a6a002c01100090b9600882e48a67004495b452f80225442292c0110e31088600882208a470044734452180223a42288c0110f39143e00893be8a1b004494e41e580220792254c011095113f60088df489cb004468444dd80223b4a071c01101c512de0088eac893f004473c413f802204fa24ec0111d95124e0088d9a890b00443d144838022514223fc0110e0d11ee00887c088a70044a53445180221b82212c011256910860088566882b00449a9440d80224d0a0e4c0110cb900ce008803280eb07242068075084508962b5881681e349e45ed40758392089403a80f10fba00041cd838d062210845de4225a31607242068001044a392c10b8d54844b08341078d6080eb11440e4840d082a01d41128469084908960008d55041a358203ac395073601d4979822488a3072420a85d30b9211441468d6a88a3072420686af013241ea218c53f085f17946a9442b809a10ea212c0011d9a08347294225844a0d3c9664423800210942118e4a884b000410682011c85108e10681f71ced103620687e701e1108600084211c96399c1788dee88434cbc17782f31bf5107e3b186ec882b0e541cd89950b1a2ab2206c0011cb6072476a8099041635d2184c0570ad604a217ecb8b16e6067c5ac428f800208240fe8e42845f50244754205841207c474341c98fd603c60788ee3000239bc0e4820b1b11072677180011cde07241028ec48393072477180011cde0e7c2e9838d0b820e6c117907f03e6386c1888e9b05da209403a8d6f1b7e41ac7a9826509da332c78241c9800241fc1478ee3000239bc17e88251ade0722147cee3000239bc14782fd83e63a6a147cf31072a0e6ca0a828f1e8611942358f191e0a28dc556428f8ba61724824850e845f000473780f11dc6082c0f98d8923163a6a078c0011cde1fb404c80f083933d4c79880011cde0e7c2e9838d0b8213ac6df8265097a08d46694121802217cc30480e102420e541c68199127e0a6c0c44121802214a425285f302e618242eb8121017e3ab40dac0f7251a04e61c28188824317cc0b984eb09ce15bc96340b7838e08ea028d3131f0205647cb40458022072400a404380364e5201bc03718e606b461340378346069c609402d836a19b4022885c804f0e94a22401f92462442008c02d003e00444ff8431045d004600f8827008618943108011004e00b44ef4027905a282a00fc03713fe02dc2f98173005a009c00f89df137606944e3860d251616a404889e700a218a409040b7805a114201bc02d2a45004601b80110726208a02ec51d0611016e305881c80a3108420f8050807f17042e4862a805b00fc4ff802d0862282a016c2fd0272017432986450dd600b44e88a05016e00fc4ff805b051e0fd62ff823387ae000a016c02d077208ca09cc02d007e27fc9308138861302346e242fd938e00fc24f428f80ba00fc4ff8037084214549fc842e84670aec184918280630f6c018421386da4b5209ec5ff1b8903b683e94d523d901b61ef92ca80bb00b4160884b005a0ee401f848513fd00b6016803f0279012e415945880630db4628402d80960174425803f13fe084c00f802d019210941dd8031003e040c094938880bb01b4025c05d007e084c02582330a4e183c2d5406d807e27fc0368483058d01b61dd806d04260eec0188027003e00b423d938902520dcc9a7840b07be03b202dc43100b5084e2fb8173007e27fc212804b0cb600c400f821281673c340fa820f2365022610b820d1f81021e9618087040a08240f891a4810f12dc0f9930280db00dc210802d20f23902033c3d71365017602e803f13fe00dc21093f90849017601f89ff00ba545402e8421004e007c20f806d0dce48d4911809313ce118c80b405d8c8a007c04384150166194c32280890dde021c01f806700ba491c3f5820d2411017632986450dde017210ac6db1ba902ce3f386530c8a02243778087007e01764ff806724a610c402e4089806e194c32286f310963962043c03f13fe00dc2108423083e14249b2850d0c2e022495093a1094602cc36180868167108420f80370a1a4d9404492a12742128c361803f13fe069c512851b1469022621080370846142430b803f051d021e544851b153101b64f686dd1399012e2e485c10fe200fc043804b0fce103402e87e10165012e043838d072a194c32283f500961da4376404b87ea0bf404385c10842009c00f8423083e13b4036804b08ba0222025c4af000200dc20f804b1df23a8c7278ef10e3e08c455d85351551012e01b82150cd2000479c8e5b1d5e1c946de8231009508560008027042a391c107927d1ab908560008209042a49f46aa43f585fa021c2e08423083e0fd422984ed0856503a229c6530c8a1db4376442b871a17042108027083e06249fd845313cd0fd61fa808705fa1fc401f86530c8a14d424e86ed00ba35e479a8f530fd61eaa1fac08705fa)) (q (ReplayFast.packedGroup 6 0x4b42bd42f38bfe204a177c21b0dfa14f2138c7d91abd09b63f883ed252508c60df81c1282d048e0918231064243ea118c327063e466a091d1c5063e43f2033c12300ce0e140df81c3037a0dcc189899d010d06de0df81bd22aa472c8e3406780ce048c1ee83e107be0f1406482ef036e2af45518a6d153e2adc1d782d102e2181c2ef882b03be2004138899924ce236c1368812836f0bbc09183dd07c208c457181b715a508c61d982ef0192019c09183dd05e62b0456782d1038e0d6c4bb823085e70bbc06481df036e2b7c41582a704e3019c09181bf23460ffc8cf81bf037a09c2177c0c900ce048c1ee83db07c206fc0de8aa515e22b5c5618aed054e071c415915522a20ffc138c7db010d08c62ef882b0cf106de0df81bd054e077c0e3912e80cf0bbc09183e1036e019c0d38a3880cf06dc177812300ce0f740d38a1280cf0bbc41581b70c02019c2ef812307b60f7c1e28025005e0bcc408947b080a053411881a7143108c61d781bf05a208c48d1832721fd08c60b881bf037a09c4136914121f2239409789a5142208c440140ed8dee03b4139827120ed10160db840505dd0bce0db82ef05e610160d38a1485e7048c1ed89d7135605c409183c505a253340d38a10836f019c17785df02460f741ed83e107be0f140df81bd14da29d454d8a7914e20ecc3cc85ff10560b4410d8a8b036e0bcc4cc804b10062a143698405102626aca668e6b04623b02202c6f70ef90bce93388db10263b041388e96836f29c454d8a6d0caa193c32386ed0e362a5417986fd0db23d12033c12307ba0f841ef86550c9e191c425881b0dda019c5368a95153629c4155868a80cf272432a864710961bb4327812310360bbc1ee83e100ce2b8c560866d29362b82033c3b30c0205c4425882702460f741ed83e1078a1e6420281b715922ba459282d100cd10161d98af1167a2b4c168800704364c7a0dbc6550c8e212c376864f0246206c1ee83db080a2bbc0db949b1585101630081710246212c41383dd05e62b44003899924ce36342ce8acc85e70b441d983c5072a0e4c10d94cd00ce236c4d589991b1a1a144828b2885df032409183dd07b60f7c1e28ab715262bb45678adf05a205c4a6688d1145e04bc1ae828f83be0ca2091c123071a10441478123040b1fa4102428f82460e342054205837e06f41028eaf1c8e07dc7394205837e06f414782051cb509361b9840a82471ae409141fd837e06f412641b78db22bba091c1fd05de101420983bb076e048c0df81bd0fca06da091c1230cd61fdc0df81bd083e285497082f30dc1048e00e802f0192048c34386e68dc33f040fd91408d0f06f43fb909f046242aa20fc41f046205947e0441f82ca3f92202c41105df06fc0e081c3037a0bbc4b383a285df10140df81bd0fce021a0fec03b25261ae40fe84050caa191c0df81bd010e107c7bb41b7836e0bbc8cf81f51fc507f61db80c9005e0eec00e83b702461b9c37986870dc22b7c5178a5f038e041c0fe46e1837e06f437092db038e0a9c22586e3037e0704523882b053e1c4453346f38fda104a371c1ad136d1b863708a4a8d0f1a1c3718a4a8d0f1b9c017801d0246195432786470cb206f43438a2f14be2ccc08394fe8d0f1bcc0d68a61106a1a1a379c1bd146220d4a7d46e794822adc0d68a1083fb06fc0de9091211e07f484d444b837e06f422546e395be1b860d68a148dbf3f5c0fa919a8d7b07040e183b92a3a54241d142ef840e07c47e940c98c8e00740178659019221342d287a702521ae42d486df05de1af44e942ef8192007401785a5025249dc42686470d7216a436f93f515b62c2452c808b020e16a417746bd82161af2177c64f004a06f42cf845b05dd1af60df81bd0f321af47c746df8c8e00749fa86590f4e06fc0de8a15144e287c3cc86d5144210a480191ad03ea45ca36ac5f10c751af684e81f521491ae600e8025011d1ad6989805102c21ace0b38f7a8d5b0ee400e81c1037a00ac16086e32a391aa60df8025005e070c0a7937702a503264db869b13b617cc00e802f0b4a04a40c483c10b52167c35489d30be606241e080250c9e116c323801d27ea00bc4bc802b140227bc04889e30192042c29b867a8d571b7408046a9906e1aa45518ab1019a2aca354c6d913a627bc08089f28d3726dc4ed81ab13791a4e1c681888d0f195432386ed037a292c53086871482071c8cb410d825a0432346c6550c8e49841e086eb2a391a2e37e86d923d11a260df81c326711a1e36c8a408d0b2ae4a2c8b1a828306fc0e181408d0320fc130467f8f5a0cb2177cf851f063df42308f890fda1f847c082ef1f1d19ee33d867f218e11b485e467f88c6119c85f467b9f0a3e0c22f8f868343276c0d089bc8ceb007401781c3037a0c4c18887a5024919b636c8ae08cd72a8c5088107148119a60b983db07764a4a196c2d1065919969c88b990dae2e82242c4851f3a44140b49086890b12147c38163216112160ae815b1fd50e7e15093e1093d020e000839f010609743a884848cc7183c227886c8cc30b4c9b9465f8b4a1e9a32ec5e511bd196e26285b50aa9195e1f481b28ca70fa431742d78c160b5a326c2a92639191628a938c8c83103c3ec86308c771824294862a8c6b0eec2f9916b0c6a062231cc6170c6f49a48b68492805300a4011852e8c6b) (q (ReplayFast.packedGroup 6 0x385a336c3d724dd19a61858d5b07f9031e1f380c68383024c0e081bd27fa019a0fad18d0cd246c40fa90208cd3083c0fb8fce80570074012802b01921f843f6852e8cbf086c14040c79a3e1efc79780c68c4f182c31585f30cd90c0e18186550c9e191c32c8b3710522cca1fec6550c9e191c32c83fd1df62bda25fd26728f9111e82291a922ce07d47fb41f383e646ca211d20d235207dc8b3422f845e0fea200c3b328b21b749cd40b381663c348a0820323250ff641c883515f50c9e1af836b14310c2e25f93f2860720d44158b3c8387177c223413f8dee4252076d1870bad024e1858a0101da04fc4ed83fd08061024049883513f605061b980c8812706fc00e8025037a05044e181c32526170c2e5817319ce26f46c381a301264e044fd41c3837e00740128e9b0e0207d40478d88828306fc00e81752526172474d8701033207d4181413f81da0d5c18582a5027e0f1c1e483cd0796275c4e78a071386315c9db861905220d04975413f940220dc1d483f107f623ac4cd869b106e0ea470089e924c2272436c800729a627ec2f289ef1b6e0322076c30b02820b3407683c10d3503b60a080ed06160b2c4ed813f03864a4c388836b136d04fe1858141059603b44ed8a01106e0b34193813f03ea007401281c32526023c6b041c387d21b9a09fc64f0c8e06fc32c81c31cee04fc1f48750864f06fc0e181bd06ca0d7c0f989d313ae0c4c34488fb0f923a6a076c17502e603b20a0c30b14020c9c20384010282274c21182bb139e189c4208a068c4f195432781bf037a201c38d86fd0c4e4a4c76d8e8d03e63982313c7171dba07cc74744239402195432386ed13921b640e380090e324a4a0a0c401080e280432a8647037e00740e080250056050437689c90db2002429187191db207cc74541418802101c50086550c9e00740e0802500560aec4e78841140e1c6c37e81411db63b742914141939e070c0de83111402195432788070dfa1c6c21181df03e607fc4eb8fbb0e820502211c1bf003a0704012802b1d1a3a3c2914327861628040df8327076e103c37083db07c20f744eb8a07139e20a437e81df236d0c9e1858a01037e06f406489fb106a0c9c8d4916703ee07d490686271fed0c9e0df801d004a06f40479044861706fc00e81c3037a00ac19382bf0582273c4e48423137a0314185865f13a6071c3ab89d707b605041a6884b01921efc4fd8a071056413c8b3817d208a1d0484f465f864e0edc18584230ce90c2e19382c1003a00ac21180c5137a272415f89cf07fa100c204830b038e0dcc4e9430b8c8e19640de8669252605d401d8e6d1b2a270c3fb817d034639946f689fb0616197a334c1bf0e42077c1b889d688470c9c16089c9057e273c0b983bb0de6281c3a989d3038e108c1fe840925261c0441580c913f5108e19382c113920afc4e7875313a6071c1dd81bf0eae275c33483db0846103c3b887128eaf06fc0de81df06b644c23a9c3bb037e007401281bd0056023c4db83730a5e3edc3ed86c32726278c4eb808b1ee5131e3068537098d1d464ed86e7938606944db432793b61a6c3739463064d1b9e4ed8849064d1b7e3698cde897f20e44158afc868f06fc0de84bf0dce1b7a1a1c34706860e8a3a3c01b002e054a0f2c36f03c91b9e15286e68cdb19b406445398fe614e22b6c6190ad9040e1db8102807b11ac01e438386ba0e0a27ec30509f904f6417813c8e830124833473b877251b2014c01b0051084e1ed82128e7312848c541b986de06e2396c6071a9d15ce41f85728e43000472147198002397a38bc0011cc51c560008e1e8e27000472d47118002392a383c0011c8d1c060008e6e800f20d400342eb87560baa171c3b105c51bfe8b68e7086f70dec43046e38756225a346ce251e6507961f181e48d0f54046124533877e14ca27ec6a52a5d088627e82208cd7093ca8f463b876a51ca24ec36f0939138e6db906089bb0d5ca54426f838613720d0c3e11082524a063c1bf29c9020e06389c9037e0704152826f01060e141dc83c1282e0682041c01d005e0a9404189cf09c64aaa041c9cf054a18ec33585f3019219ac152951d0da600ec0df801d038200bc0e189db136e06944e183e90c1a3c9c14f80830ea618aa335c32713b518eea8e86e9038206f4a2444e387ba020c371426f818e2724152868d04de1a1c4e7426f834252b407641a18cd62b12063c9c9018e0ab44ed40ed834219ac53e40c7838206f415283b92a3a097413786e9054a09a40df801d0056031c4258287298203b43a781f084df0ee4152951d0da600ec37981c1037a097432a86470dd61a3427189bd0e8a26649338a01140e04f44fd884d0c7503b615280ed210209bc8db46f38382070c3f883e107451b8632a864f07c24d72225c2d11d1108263708a1283e306fc22581f1234607dc8f341f183e208248d946e7837e06f425f81f1040e3f1235ec6bd00cd1b8e1ee82bb0d791b86538812f15851aa62ae91868d171d1ca3d468785760f749559183040a1af2342c82b1b1919b641f860b0cda1e2c342466d803a00bc0de85a5024a19b2342c675003a00bc0e181bd0b4a1f94437467986321f94188466d8fb21f3418b466b937a06ac4db441f837e0dbc3548350880b210c6ad4327936e06c44fd432185a252d214cc5df053109b60ba826c863f) (ReplayFast.packedGroup 6 0xcd42aa8553025a1eb407f810f0f224a6c53d819d14ed15be18f85fb0c06189c2f3816f033e191c48f817b082e10742c783350aaa04b409b87a90cb90c7e2bc86d50bf612a4313831f14aa081c543847f14450c7e31c85fb0c0612a43138417083a15bc0b88645121a24444958923063e17cca1380ff0aa90c7e254841d083228fc18f929a8c8b15e427284a9082e106c26184c50dae1b74055917914c6290c0368a3e8adf18e42fd86030af2139425484170836191c2b7890d0986131436986dd015645e45318a4307720b0454092ca8c7315e431385e30daa27aa2fdc59f13e915e642684a889cb12a442684e50bb21912272c4a9109a14542cf85a90bf62c2c2728b130af2167c2d48b0b0c0617cc32a8a5289cb16a42fd8515095230bc2f88b05022213922fdc5150ca64e322bcc62b0c1a17ec2548627082e107420c86550c72509c1dd80ff2726155448f892b0c8e15e40b887ad14f518e651f8a0d02e218e232ac4a90c4e05bc32a8335093e0f6c1b893930f5204b4a4e4655882e107420d816f0b720cd449187ad0aaa042450d46538ca6195232ec4a90c4e283450d810f0062285a32cc7a9066919562f889eb0a32282425481111405194e2f985330b3e194c30189f48ca712a4313859f082e107420d85b912461554329812d2536195452e8a3f0262283232ac627083a105c20d85b91246154c3c8855501fe12a4084810f0caa0cd43d68a17033a286a32ac59f1455194e313859f0b1e2974327c109145512a625489dc8c8f107420d860311c118e6098849e8c6f1b545914335883a106419a46358c4217cca1381730fe2132c27980d28c5f17cc9c646278b4a27c22c7c603093d007e2f184c5003e1552272c4e5161d15be20b841d083617a436b89348a6705bc4df449f883a106424f452198ae141ca81450d904e01d2254c4a90a1a14844248a230356518c52a45218a1a2124984450d8a1a12a44f589b90a66282441881a5138a04842904533895227ac41f86d48a1b12a458e8a33034a2a5c28685258daa209c090450f8782227c05c8189017a08a2228c417083a36ec3cc932c866b114419a450d8a1e298a254c50d095217cc292938f140514964248a02895314842548a0c8a4306ac4df4511887610e400b903a8a1f06ac519450d8b52105c20d86d7106e17a41d48e011342244c26184e58a32279226cc5f30782227c1398188896f0b4c3e144a9835626e224fc451125a15ea24ec92d092724842aa448d909e4b2a241c60d0be618aa23fc60502e2107420d865d125a107420c81310af511ee1db934688a7483481481ff2365114620d841d11bd10962949282884301f44c94125809e52dc092441f8c1a0ffe0e0819887fb1364a804347874e368a193c617094a17e40a681b5072a0e340cc8011031106d60b981b50bad0c8e0a6930e8617385c1f393df00850c0e1e0818a80b720fc02d42e5a56622da14dc6090a524f9a00ec01d0c7109ce00e858e84db00742b74231803a0c8a114c01d0ca5088600e862e8413007431b4121803a0482103c01d0c69004600e8010800b00740024205803a0b920fec01d295507ee00e853283e3007429241e5803a08820ebc01d0a41072600e85108383007428741bf803a14320dec01d03c906de00e84a882af007427240e3803a038a0a6c01d096d050600e849e8247007424e40c7803a124a04ac01d0905024e00e847e810f007423d4083803a114a033c01d08a100ce00e8424805f0074210402b803a0722012c033003b06f4012801d037e024c0158087005e023c033402f810e020c0158827005e276a043c093037e06f404387e70055020e0158093040a00ac04983ff0d79019e3f492da80c716ec0cc402f8566020a015c01d004a023c049802b00ce0ee4a8e86d300761bcc04a812306061ba40e086550c9e191c00e8659005e4d6c143934107ba08c2017c0c70056024c03383b92a3a1b4c01d86f3012a048c18194af0d5a0a1c0498067037a06fc0ab8063077254744298025005e05340df814103ae081c3a78f951fa209cc1044141837e06f486f8d4b1f55048e01581410245055e43f81fb040e418a091c093082600aa063c09300561a6c2094095812600ac033822901061a22015c9db00560acc1fc80828057031c0158093036e09b404981bf037a021c0db802b0c9e191ca4883fd0d8a14b4313402b8056024c0df801d004a06f406381b7010e048c1a380950d8616a41fe4123864e1b8457240c78246024c0df8025037a055c06385a927f603263f692da818f048c04981bf004a06f418583fd230a1f5c96d8ddf27f500ae0158123012606fc012802f037a0c74063814f083e032418591a303e206dc97090ff0fc61f5c9fd848d03fa47c422e91d50d2a1e1414d441f812606fc0de836f083e021c93587cb2a6100ae049869b036e19a4091869b012606fc0de8087003a00bc2d2802b02491b861b18a1c8d37024c0df81bd0fda1a6a136c59f0615055e04987ed03e1048e012802f0d12048c37083fd0616031c0ab838529c5055e0638025005e09b4a4881568dc3048c012802f01921b841b786e78b3e054a370c0c9012606fc0de80870d731f8418b4123824606f40df80930d371ae496d41238d12024c0df81bd0fda1f843ea831706a2048c0648ae510722bb2344c09303e21fb40db46758f7a)))) (q (q (ReplayFast.packedGroup 6 0x49ec1a34121890e2f842cd8b55034a06ac5c38b6f02ea18342f981210fe20fb49db8c5722da13645ce862717a6101437f87471c4a0f1c1b08c090b9a08840fd8837056e4b1c5e18da7035e476c3c894bf17fd189e2cd8573024115fe2f9916b0312013c04f4121890e2f84605882d0b362d540d58b6f0be606945c3857f17860d9c0908b9d0782227c0c4804f013e2f4c2adc2d1296a16945ff4121890e2f841b3882d079a06ac5b781a5170e166c2ad8c09068e23ac4cd945902422fda2adc5f30b52131c5f68bf70b4a51642f48bff133e1e6408584290ab515fe2438be1105a166c5aa81ab16de17cc0d28b8707520efc6f8916b0236027c5e983610afe498405c8bf704522ec43138c090562537c700462797ee36dc5ff848717c2166c2d4884917da138c21482ad239915fe090841f877e45ac2f98df10236027c71c868d2801027e1f2841f013e06ca243c59b0c4e4ba41db84870afe18e2313c62716aa18dc3238b9d17862d542cd8207170e0eec4268df908222f4c0a883dd025e53bc5d881c7054e4382323c6371786302c2cd8627040e2e1c30383d9077621346fc841325562f4c1ab8bb1025e0b440ef832911a626b4a8286459966302231bd3cf0b35189e31386370c732dbc5aa8bc3020e2e742cd819f170e4a6c42685a508262ffc093837124b61d1c5fb81d30ade53fc604463796de2d540cf8b8707be166c1db93ac8c4f166c5b78b55033e2e1c1ef83b92759166e60385e70b360f843138b6f07764e8a313c58f180d17ee0d485fa8b37166c5d88c0716aa069c2fdd2b3170d166e603859b0bcf2f840d88b548b37302c1eb8c070bfe163c5b7859b181220bc09e89ab1336001c5ce926117ee000e36b851b0005166e603858f16de212c1438b55034e2e1a2c7c1ad16a915fe1dd92e882af18540ab457b803615320abc8210f6a055a2bcc84d0da915be2f885371ac9152609e92b3176107963618992812b461438787b50f7602540f286c10eed151636a8bf68a430aec1b9934e89a721349c944c58582212ca574473875220dc15892f4850b198c03a401f803e11cc0d689b8839307243f786c1050a00aa254c371251d10d62528e108837385c2a086190a42134a20cc3df0c26131403244178a4e10d219ac459064f02ec05f8024863f4cac2ac42058f321562051c6130a8217dc0b9819724d2162404183950145011e0708326803f0c7c4df801f08e626e44fa84a91056069c2ff89c50c260f7c032832f033227c40a2833513aa011c08d814c808f184c1ef916d065e27c419a89d5036e27ac03285df082e10649c4841b013e146c28b8205140627940298047089e037490f4533920a166c03a45218a0e165a262c2730331127e8a9814c892f3724019401f937e0c7c00f8a09092e127c59381a115f1127e24f8af5108228ac0d384751521127e0d089dc892f007c4fe81b11371122e42582c1050d1146a2c82a929bd10762a48145022a507a20dc4170836187c2d689431396243c1e0948709890cd62f28450863f26e419a8131063e28fc0998a4f07ca3c7a18fc473066a0c7c0988133083a06c40968a7f15ce11fe1f2904286ff0dfc4c1441d877604c4096841d031217dc23f8a8c883b04b4098841d077604740278a8d03160f7c031441d825a04c4099841d284a271220ec12d083a0014a6c8a8c883b04b4011807d00f601c420e812902aa2baa20ec15f082e10642b58ff8866b0c7c2398335092e06c44e289dd091627c21bfc54502990cd624b8521147e177c24f8a690c32106420e85fd0af624cc46c884126460a5c52787a9066a0dfc19681031499127e299858e892f17f40b885df093d00ce019929689170eec1ef801c865f0eec1ef8208863f007c4fe831f0a9e15d400f841708320cbc24b8ee50b56122c2b78d62892f153c2ba801f0b560c7c1978419092e15be2ed8417083a10640af8165093a159a24bc47d092e35a2272c07720764c92197c5db0c06105c20e8647093e247c19744939096040a23fc3df00c6509a18fc47f138a0c7c504849309c914860d88a5089cb007c4fe84a983622772249c9bf08eb040c122431f863e11ce00f89fc863f0c7c504432f82b2155218fc1b1108227720cec1df065d007e254859f0af2067418f801f165e297431883e108e9007e18f819d0af21394254862708e629a42f99179284e02ac07f8637082e107420d801e88e715e4254863107c211cc23ac7d928bd11ce25484e50c621ea418f85790c4e16a420b841d0832106c52985e50daa044452a8a630dae130c486891112562424491857f08ea15540ad8a0c863f0c7c29086270bce105c20e849308e51486313859f0c9d11ce18f859f0952067459785a91616139420b8419120e11cc08886b716550c7e0ce831f0c0a14842b78131147515be31385e702de127a290c6050c4e179c0b784a90cb218c218fc6270bce06742bc84e50952105c20e841908360c7c2908a9d0c621ea436a8111150e2a5c36b84c3121a24ac2bf8133141d14860ce8a09095236bc3138419253604b430685e70b52105c20e84cb0c6214843d4857f125a24842aa84ff0af21394313854f0b52105c20c862b242a17c40be82c520ad0c7e18f89d9033a12a49918a08863f06742548a9d14f6182c95d419d8952189c20b841d0bf6180c18f816f0bce191c48f856f0b1e) (ReplayFast.packedGroup 6 0x174e2e9909500e9165e3e88596848700041dc82431ea11d8e16881071a6d1d8641c883517c91d7e41c882b106a34823acc3bd25091d5e2de8e04881b0ab45db4231881a04ea0e6c1cd0461037604c80dc8d0f10e433e86868ea7129429585088ea305dc9d5472187e62db45a9810717811c663ba876f1f851c5e1e081888de70c14379471397d636ec5de44b786de12da388cbdf1b762eea379c2d306a918d631a845286330c643e783108ddb000482e433fa44200f419f92148dc302e405e8082815316fc05446c385b20d2a329c5470f1d087605c8652828301dca5e40a381224c54038819680ab184c1f49269033205140a040038c360154455805500064f2c95587eb2305000e02a80a300060874247882f0342545a10ec061018f20aca8b408d905620d466440038146015415e821d00aa031c930824503420e5ca8b83d7011a069c0018b58811b17740468b8a891f2e2c0d38b58843b015415e821d01fa498412280a30342545c24781a70dc22d62247c6e117150af65bc81a7168d087602a9261048a087428b85a1116d087602a80fd00aa028c030821d057a069c181c59d16a50af62ce8b84848b2d440d38b82843b0e5c0e140fd969203d60d38b7a818f0b049e040a3a79601560ba86132946123c1e0926101460fa410e92690332037c04180bd22a6061418180550b82097413283a3057a47ac07a40a3891e028c1ef80fd104e4b2c0638245093f20ac41a8c1081fb184c19780fd0d860194a5181a1180a2f64190849f17911b0e23a8b5a81fb03f4309806524c20cbc2ef94a30916127c3618baf17ea2f0460186e1875e53cc09e46c38bfe1ba436186e117491ba65e78321177d1b862ff86c3011a2f1a361c3210386146c5eb40fd80ca184c19785df29462d2c5a9849f16920d6c07e44d9905620d463840c7893e0192051c0a3104e031c0d8883304c22d6a063c827018e09845f340c7900e1a52051c48f24c2031c0d88b510bba1b0ca518b4b0782184c934819701460e440a2814916a6136401280bd22a606145a4879901fe0b441ac94308d87127c5a4859d16a649845a885dd29462d2c1ac80fda9462d2c16883c10c261e64a1880ff031206142de80b9017a053404180fd071e0662063cb4d018e528c5e5861324d2065c051839117be1364041915306422eea063d4a317962d341e080e7093e031c5dd86bd97be0c861ae83208147365c05146ad883a454c0df814d0292020c34dc41509b1127e20e849e8d2b20e44158be68d130ab45d2408d827a146c046448fa566527ca51806507be03440d0848f0d2a06b45ad8b4b168e1a245ac469596c22d945ba8b730d13077c334c2af0dfa49b409e46638046005c094465d82b642ea16ac6f705a9196698894568cab008c22d4653817a0092327c78901f61532323cf4b1359191632192a68c831bf410d853d1331025629580948c734dfc4a94637864e4a8a31ac2171fa9092e121824b0745189e2dd8e388bf7120c30683ed298a208a2f3c0991f6d143e2f9850e805b15ec9fa401f803e00b22d7c01f1271166e10f81c08b1f26440a745498aba260a060c0c101c515166a39439257d13161dc84c4883f17943cc94c8873f0b1442c92c685d70efc2bf40e59336534c072931a85430f0400e40e58b5e0baa049c2bd043a0f041f481751bb638c4791809305420e7c07280df083e3a9226cc4ad2571107e2e081fa880b0b449e64341a31206da117c84b050d025641e809484530f84420947482431014117834117c2107c603812118164edc62b8b5509b206ac5b7412196aa08a4604834117c20f34416841f180e0ea4117840502420a940d58b6f078249842bf8bf717a638041b09290845308a420f8849180d08a61a08be104522dbc0d58b5484531514604834117c220b420f8c07075208bc2028121054a0f042f9889f090649840c480bd017214545fb822925ea1bf45d8454596aa0d045f0841f180e06aca318b6e883f179c1a0c22f080a048415283df07720aec5d8841f1b5e4a6c068812d0a8a302c2658631108e1bdc3d4840f06ae0d022a2c41f109a048411782c1181220a420f83b916aa10141ef840f06ae040c2d2939317862ffc1908bd2883f301c2a2841f1082302a20fc121180e107c1174545845e048415d8bb1077210141ef82a5081e0d5c2a28c0b276e315c0678d5f025a034437b87a906830d04a2d8bd28a8b08bc090841f85762ec41608c09054a1bf41eb82c917ee49842c742c98bfe20d4a3c422f880a04842a282c917c215246038849173a0ecc2028121054a2d540d58b6f090614dc3b08bf7083e033c5e18c0b06ce20b41e6822e8a932f8409085fb058515165ce84050a92301c103884d0b4a2dbc0818bff1786496c2a245498a92163e2c78b6e8a932e74202859b1812001c4cc92670a92302c23ac84108e915262a484048b370eec5ce840502420afc4258bb102064e4c5e1824529de2f4c0e38c0b03be20ac8a0855ba9024b3403f9424890f49dc2f981730fe2182c2658631185e13cc31a946b0bad10162028b8716aa06945f0819f16de0eec0d38c07109a4e4c5e98151025e121c1ab83730ab62f0a243c84d07764e4c5e98363221510165c38b55034a2f840cf8b6f0776069c6038827080a302c1f08640880b2e1c5aa81a517c2067c5b781a7180e20a43224347a502)) (q (ReplayFast.packedGroup 6 0x146c37447259286266c4a092670e4a2ed4a588ba48e4b04f4374cbc7019a007460145cd97ae04f45d345bd834e0eec2ff85bd2a262ddc4cc89a10b5a1b7493388b90a3636345c58b7d07b6173407e836d25ed17361d980cd0b9a2e1415f9023057a02aca4745bd8bba069c2ff85bd0c3e146c5c582c10b9a4f0407e45cd87760e0c6fc8b7c8b7b25049338d8d16fa0dc42629183171604f415e40318062084c021807f26e24f5a2a1c3bb28c9136626c82c90da217fc0d68b5f0b5a145c28d8b6916e6124c5b185a7019a2db226cc4d90a86146c0d68b728a87136436885ff0bba187c4a09267035a2dcc09e92b30f01136616083b90da20f7c9f142c980960482151c2b5016d02362a182a28097023402592b3048909f60e3823884c306b45b5412b904e0984095422f874e0e945c840dd857e08ba046c04b256603740468b4281bb023402581a904fa037441382c918b220bca4a8c5a8593012c1ee88272926136206ec04b0d8e09f404680030b2e0372046c04b0592209c0d393cb0da2002ca4a808c899320ac5c6444f90562f221d0c82b17b10e5e36e8ca285930b24363804a8593000c13e81a7091e0e5c06b8b7684fb012c3688263279508ce1f19346842b2d740578b7683df16b464f40d78a3616b2025c0d70342012a09fc3cf027d012e025821503de2eb210ac04b17f907be02580d7048a2d4403280d12946184c2ff81ad16d616f4197821b17ea20ac374849317f607bc155866c827f077c13e404b827e2edc09f804b0efa000c2ff8bb5171e20bc2d6413f8096035c09f821500ca03445ad800316b204f44d788c10b9a2d1210ad517105617fc09f804b00062d1410a848e827f012c24f80d700960b24227813f0c260cbc03294a307be000c392871b0cca30145ec89a309920c840558bc90786083209fc82b07ae17fc03283bb0006199471c85bf027e146c119413f800617fc39e8ba11332499c2d688130a2a04fc1d0444f889e545a264c5dd124e239c264444f9056069c0258003091e113c5bb42c980960b245ad85ff00062d141d986bd16b10fd61da86bc842b146c10a42c9835a0fd4a518b6500062dcc5af8b75079e1bf415582c8889f146c37e844e87eb069c0d68c811906146c36b882f07e9012e02580d70f162d1c0d38b79176e184ca51832f10562e9c5d783210f1b124c5d2478b968e1e060d68b608eeb305c0d18c2a80971dd4025875f90562d6a025c77501ae212c02581032946184c0018781050e0cbc15285a10ebe17fc5ad475f8ebe086c3c5475f8ebe30cc0e18c3a8f032d1410d83b328b22d6c5a58b49168226641eb82d102de236a3bac0d71096012ca51818f000617740d6878110561dd45d1478990562dd23c0c1ad01ae212c02581032946184c0c780030bba1e04143832f054a16843c4821b0eea17fc3c5c4010b5a145c0e38bbc8f132e4c5c8832117351e060d680d70096212c08194a316c62d94190859d16d9012e001804b2a2e20ac2ff85a1116e145c2d68b448097000c2ee81a7171a2ddc1cb804b1056268c49385a1116e145c30f477d8a362ed23bcc82b106a33ca3bac21b01ae2dd45c68bd90f060ecc30983cf06e60cbc5e483ef18091d8e01881268ebf145c5cb419d86c606723aed03f27d51cf6a2c8ba08e4b51645d14719869e0e1c20746ed96ea02bc5d145978a362d6206bc0d70b2e06c45a846bd905253d21a3c837068d035e25780d68aaf20dc2ab467f8e7a1c92211c3c10845197e0b990ea8c9b0eb43b1430d861a1bb22e6c2ab0cbd11ee1ed847a898f17c426344e587a61732095c75f0255120624084e484530edc11445cd826619fa06bc59701ae145c0d885a1169d16f60018b988b2f2f7406b85a10a2e2f6a2abc6d729a514ee0848cfa8a270e9c32644518752114206bc0d72795113e1d982ab25e9035e06b80030d2a04d206bd4a301ae09821f7c79906ba0b44085855687870efc08d818485271b5c67241ef97f62ff437e8bac826b03740d88bdd17ce4b5c5ca40dd96b62d1496b8b50815349a41c880a90b11035e2d080d701ba1dd429d40d78b42209c03a844f0eea183c00185130a76524406b8ea129d20064663906d07de165c3f585bd0b9a17442a0878d12f20f0c1d1813505261c6428440d78eea144c29d9491104e05d406b851509ea01d4001949f21d6177c3be86bc81af1dd428980e703de035c3c441ef8eea14ec00187eb0fce1dec0f787808a77000c30d853b0ef1144e9e5844f0c1e000c30d8c5724d221441c2878f0eba144c83c878a8f1f183c9348385089e000c458850b0f1712b4720949e889f113c72b87750f131fac3c0c7e701323f0a3bcc3a10ef11df673e85ff0c3e250c4cd8711036241d45a347798de23cf433291d88d7b1de45e58bbb0d7a2d323bcc1b1168e2d2c5a494e116a51dd600182c28837052c3e2841a8edf00ec3b788dc8ee720ac5f9477187a60f5c5d3471b9822146c5fe465d8cba442a365c08920511a6636586990e9e1c6a3b7c6d3087d1cde3088ee68c6b319c0d38cc48847045c10e420d8c1e06640a2814c83e7108c0f98201041a4502229c4530c6a3fdc10191a883e707cc8c9409b8c7e026a362c6430c961b12395d1d70e4a491c395924e8e4b1c9439b92488edb05dc454476b9cae5204a1692cd29121eba3b4d2e303091d96a7480190251) (q (ReplayFast.packedGroup 6 0x9e5a6802716ae2d442d4944d163203c40dd88490b4a2d4c2d484291c6a2d6c41685030bc614c49598e3516b620b45a98b470b6a36ec7758b490f221a1c0e68b4b1e2203522dacb530a7e26644cf9267124636342a9855516961e440e687208a07032c2c18b4520aa1b74a80905e88e704b40df43cb8dba516470689a0804f2d445a68b5716b2009c9598b47004e4acc34085030dfa0f2c239450396b620fc06786f7075220dc97a83cb8b521df2013c027169906ee2cf8120804f2d445a18b1916b20f2c1d488370dae38044d288ed0b5222dc3be81bb16a636dc0138b48898720fc06742058ae6140a0ddc5e90aae2684489899f124620dc1d485f30852130c0dd85b50156062c96383bf01fe08145a447938dfa073a3c7c84b00d91e2630386bc86cb213c036435f86be0d946214783856e2d123bec519169d1cf660d8c55021e3112340cb4705622d322c1cb41015e2d12243c6310c16132c3f881730be6121c61784f30b05140e41f80cf0d0217cc2814725905220b462c471b8bd2155a281c61907da1fc462b85030dfd1c4645f88d303391aae9f7813e81af18641f693b722da3bda063c0c701ae06c45ee40d781ae098423a86aa8e0704cc0988cac8dd3177ca6942c981560a8e36c800726fe0a8a0e4c83d03910986063826117f902de05580b684c3031c0d88bdd018e20ac2ff804b059209840908bcf1b1a0e0c09987ad135a2efc4328db7250e2fd228dd299000d0b2628d80c70d56098441582c925660f7c2ff8bad2a0a26ac4cd80071732185c150930f03322fd4070802f019a454c5df451b818e146c5fd46358f2207322e6cd8d0266173228dc51b018e2ff228dc82b0362031c3748d170a36341c24986348a37012c0638d35019a34cc06b804b0c6a122c2a1851a8c6b031c31a46e981ae031c374870317b91c264d68865250d1c0e24982448dd3031c0258121177e0e0c5e7854317b91aae063824481af0984063c0d7018e1d8435580c701ae1ba423a849e8dd3031c06b81ad106a2dca355c0c701ae20d424745ab876e4e4a063c0d7104e031c6ad93cb0222031a2b3c2d1051d145e0998131195507263df8ebd12e20dbc3818709039216aa119c2a72669031e06b82330a2e031c2b386948d3704cc3d692868bbb086c16883ab038e0a3c153940b11a1159e06b882700960eec08193930242146c41585668b5b4a94943456797922e8c3558c048a370eec1ef85f7204638e434681948a2f035c17ac1ad0f1108ce06b8827018e01b434a41ef8f32533a0e6c3bd02ea0f941b782d32876504c1898ec30b660c3404382f4818f031c06bc1b101ad04d63df81b901623a0470b40fd878208ca06bc1cd01fa07bc09a804b024217f471a80d683df04d423a82c90bfa04d40d68b5f0b5a146c0888b7281fb012c0d381cd01fa32e42fe8c9f26c204d40f794590a2e146c4cc88b7197624ac2b38db7107a3c2465b918507ce14fc3d48e491955159e2d3856681fb04d4114804b026a04842fe811101f90c8e099813116f9073609a85dd0096069c191869b293e36dc8a9812116fe2f7c2fe83ed0c32315c9db916d025a38d45f2851b0dae187c4a089431256266c6e187fd0f521e440a680e11c2e0b740e681f08d370c8c0d381350096527c1e0812117762dfc1f686190412166e0668bde8acf329c65c80cd196d0c8e09a804b045201842b38061035a17740908b6316e617f41914567824217f423a80fd8bba123c07e83238a360c069ec94b0851f0f3c147423387da18641044223844608ca09ac1b102690bd62cd856084870e0417a4135848604d45f340d7972a035c5f2413586461a6c02582430242069c68d8b7f0dd22eec1df8db717be0c0409a89990a2a499c4958617256636345d48bcb07ae0f94409926903321bdc71c812d08874d9422185668dd3090c02581210d3604d4066851717be169c5ed469b8096090c09081a71a360c8c34d81730bba2dfc5f2851b0c3e25044a192671336363409e8bcb1752048c15087108d37012c09081a716fe1c6c5dd809317520f5c30b869b102226b46db886517be1ba4943469b8f521eb45e5836f05a60f946289037028e050c0e0814d0d351c6e0d38b7f070603345e58bdf05430f9415046e9825a04cc0cc83e517950c8ea4f824384860c8c02581210bfa2e8c3748bc90b5a1c6c42581032a2d1ba602584d902420eeca8b83df0e490c8e02584d9024217f42ee95170dd21c6c608861f1286266c36b94b10ffa2f243c8837322a600a430b83228e4b033400e8c04851f0d8c14746e98916545a26cc1ad16e9090e12184d88b7b04cc5be4243809604842de83df04861c9433286e91b6e1e0c28d877d0e7a2e8430b92b30036005c1e189a1076606645da8153015622e410d91b5054a08f23c1c5ff0bba187c4a0894324ce266c39e813d256616b45c74725809604842de8493009604843c185bd07be0eec42593930e491e0e6c68383135650245c847259772033400e8bd08487012c09085bd0bfe177424587251b6e454c3be861f0a42090a3bec3df0bfe146c60186170a7e4c3c0cc80e1025a07045eb8d8d0b9b1eb4a2342439b6e0eec0b989411286499c4908d8d0b9a46d41b682d30f061da412180ff06261e449448baf027a300a392c04b024216f424586e987be0eec2ff85dd0dd2187c95987248dd3) (ReplayFast.packedGroup 6 0x1324425853f272617345be444397161b4493084428787190c31f87c686f3212c2d542898fe2185414443198632048219ac33516e90c66223804b0c020c641db8157012e186c00183c3034e22ac9518ab5168a17e405d821b031207ec1bc8b5b1056183c29584a508b22c849c186f701a20a9c3364453894a14ac30787531642115c224c06719bd0f0e001804b0c36069c4558b5907862d12015c6bb0eb61d9c873802a888f0c641db8157012e186c02583730342111c42593c1272622ac5c692a31056012c2d080990c1e14ac252876b16421d6c22944478096186c00188ab1716110e5bb83c3a54602ac1554379876e1fc41f088450c2234743ae840e8557086c1558639000d0d06055843484f7086c153827a8633025c9e542bd8db20ecc3c942818bbe001c28e93d882af025c15e40d7834e06b463a409781ae2e9404b828101ae0c640ab8261168d055e5a38779176a055c5c792610f01055e5db80071332499c3c083b70832055c0908d8d174d0c6611480968503035c3c6809682af0f0c0db409781ae025c5d440d782ae035c04b824108ea2eea0abc0d7012e2eec0ab826d048109be32e816902c64232136c617077624fc023930e84b70f7c2244241969206b45b141f18c2e1cfc27e875282af09845a441499f523fdc0ae8f92827b111c8bf8452826b0abc35b874a81af04f4114813d0c320fb43f88175293e315c9db916d077e531c070804b03ae06140a4813522a609bc291824901ae07c418c87df1abd052630c868d06de055a09ec26d012e04f44138103012e09b434a813d84b62d3412d80c70502527c120813d029217fc06381211b6e06dc5ef853f0b9a2f2c1f2836f06ad04f612d8281293e031c5f2813d1356266c930800717290a0612d8be682931edc20e86130291096e1db837305022d0420c844307be11241db8617261e06648b680e103ae4e24a95825b1ded0a061ef80c7068211cc30b84930bbe0dcc1db83df066a2dcc37e813d135626bc4cd88c1081649a415280d1050209fc1bc81df100218d45b24473818e0f7c1a08b7488870f7c1a044198532012a1e1c3df06da0d5ea3394a0866b2dcc5af851b02790a662fc94270832062a136c17b0c2e09b40d6949f16b62d641ef83b724d2066406880e10cd2077c0ee8b4b05a60db496a802f081e1f24a09426d82f6124ca4f422781561b7a0a5c3ed101e1cdc3e2814b0de507263d68d8d241e370a04bc09703621ac45a381b107e2527c6db8b530bb620ec38e81c9168a000c930812116a217f42cb93d90aad07261df80070db226644d09267117204f4a468b5b01564edc62b83c3030a03cc0a641498a56053419a93e927061b94136409787e2186c2ef883902920f940d8949f0d62528c5ac83bf06de0b4c09081c90bfa2d6c04b85150c3e250c4cd82990f22185ca098029029a49a204bd4a302420dbc0d88b4707e2527c41c80971336089c1ab8298812f17f41e48db716a60f944d5892d1026025c37b87a90c2e3144934916d025a038422181fa844f528c09081b107e2527c6db8b530a7e0b4c1b783bf168e0f941d488390bbe05d445a892113361ba414c8791039a50ec1898b4501fe0c340e2821b0dba155411b8b51084e02ac2fc822709cd0d5e3c881cd20e9055e3df8156829305240d88b58829305240d88b4a829338d435883f10362527c5a38b5b0a1620e41ab87910532266493386850242012c20e824102910d5e1ab8db716a600a49ba8149024236343d689ad10ca11cc6e14149809605240db450b875220e4285800302420ab41fa450b87e2527c0d883a910722d1483a845107ea2d4409081b7048210740a4c149037d0cd62fc8613094a053466f83350a151ac60d88b488d17441ca1690f285d31ac437d868a847f17b41d580af047e51644cc89a311b621a417444ef85a20f3ca6684ee847f1b74057823f28b11a6e9a882388d030eb410d9281038e1b649cd4633875e266c31943ff87ca0ffa173c8b305ce1ffc11c40e581ca23aa10bcfef02ca42d20ffc68103fe080410b8fce83ff46c40ff90208d03482c7f78203234d19de040814e8b6b03cc9a245ad8a06483ca6b45038c061a6a272c60309ca1eb409985ac893b12740b581611f4512767f8815f220d04de1ec81370f5a4d8ca6b448da73226ba199c60707ae04dc3d694d7066626bc1c0939887eb0f34938415787ce4b546288e81259d009e5ab80270b3e055c427946116a2055c65983f506ca2d4c5a08b4524b6124c5a443f582ae32cc5a9884f168216a445b842907ea0ee4160848d098a4b7c9e7839116960d5c9c58b4887eb2d040658583168a496c5a483b706e654349c98151261640f20abcb510b4a2d64426812102ae180c1fa820707be040c2f486d7105203542da86bd07724aac60a9393081e2d4c61e8c3f06ae043ca2a43f58242055c301884d093a1b5c41485b525562d041fa8b46893b055c090884d07764e4c3018b5316964c2c3d6853f0bc649dc07f85a9116e10a424e857c82af055c5ad860d25364aec3a38631099621340818daf07be081c28384ff0faa16a43ec877d1c4210ec207833f0772140a0abc84d0d022d6c1f0860b0c624aec11486d706362d4c0ab812726162d2439090890f3219dc8454681890e2d6a2dac6f10196160c82f4503986e307462e925b188d03561d783b5182d))))) (q (q (q (ReplayFast.packedGroup 6 0x48404bc00b1686212c9c98b4b06b6112a01bc007006e070c01b826d006e10640908097075e0f7c1dd8319012a0a04144801d18810a2620c81210bfa0f7c1dd801d18ca1af46344281800e00746354037800e123c01b8261034e498495185cd16ed00de2478157000e2d1c01b800324c21aac12280c70d7a0ebc5a4426ba796025c0ab817300160a045a6826b0242528c29982aa84d70a04930800b04d60a2214bc00b16f62d0c1c18b7c81bf037c9ed426b8b4e2f6c5ca81db01320da404581c71f5e1fac7e042098a56185c0ba93f908b208220f3d457082e10dc0f342098ea614ac2fc84a50ba61d4422b85d7064e151c22441e780ea0dfa0e1c26d04c1031e06380f5800e2d6a007c65f0241001e1358473000e003ca4f40958bfa002c0e14047812a0a5a003c1e7001609ac30c83ed036238d49db8c5722da2d642ef804716a608241e08b4501ea001c4d288ed0aea2d2c75a841b0286048437b82f309fa2d3c2ab8318808f002c6dd89a511da011c0908003294603d42ba8b4a808f002c6dd89a3124e177c2fe843109ce03fc023941a852f20f470983a083cf003c0f38611009617e49e583ed276e315c8b68675028a0c9ca0d82970a82125a14bc2e125a60a5a155cb4d17be0c845e5429789fe4bf2144c59b1699079e007861504d60fb462b916d01c2079c0198281008f02fc0234281818e2d320f3c00f024209ac71a8c57276e0fb430a85fd02e61fc414085f924c212941448047036a1bfc2a69469017e0c2c32281e68503002c063831903863152135c00f2795044607b812881eb1e0c5ac40d786e2076c8b3400f8b62003a06ac00b00622d22007c0d5012e18640ba800f0016031c3f88841034211d4797829702421e2c3d485fd035a03345b28b6d079e04cc19684a711ad0356007815701ea003c06a81ad018e069c9308b5c81ab002c00780c70222068409080cd0bfa002c06a81a716ee2de41408b8505560d045c040d5834e2e2a007c26b08ea035c135809705c2186400783b907c21fc45a38b4101aa05bc4208f2f052e033c5a587a90dee0b440ef835b055e0d149e6426b968e003c36880030242055c1dc811124c20c64122848f0dae002c5a18b49075e52c44cc89a11082219c9c9826b1695003e0078475168e003c04b80d7001600c406a8b450556160c17a4405908251da17ac2ab0156001c4cc821b00162d045a8816f24ca2d2ca51812109b20bcc5a98435169d035e0888b58806f2d0c00585df0c022d1424780070556268c05589272546139a007c84102220f8430a947729320a5c37b87a9001e0eec291400f801600c43ba8037001e101415a868101ad002e00582f4874314ac38791850f763ac43da80668017002c334849e8017002c01c815680170444227800b0cba127a005c00b05eb197434a400b85ea0eec413865d2726002c30e82e10ebe19b41d08261034e0da40ef85f9127e13240c484190ab603fc09081330ace235c44a816d01161dcc2d3853526d243da17ac65d05ea1d7a355c5fd0bfe31ba0c6d385232a0632336c82b176d1976334865d0ec119a633484750cba19b21a2c8d5110e230410c827f01a20d12253c92f094e260a336c83516e606b45ac4669906a197424744059826306460a86ab080919760888e35279510161ad8404830f4e148ca818685f70eac0e3836905f5035e06b8c2885ef0a9c0e3821b079e0b441ad88b30fee0bda2e2c3870b8914ee39e853b0cb7041c0858c908c8f16ec0c541a382ae0f540d18c168c37186c6fc43d582ae025c615426b91460f540b882d10f42236c13582770e9118e636b83592869063e3d6818e857b20a415e402b8d8200aa31ac5e528a90dfe30b837e8aeb0e942ba43198632009a13dc3cf04f507c676381f088330eec20c424b8002092a0f7c5e503dd0a661dd829882af0b840ab43ef875e0fba30fc3c10ed10dfe0ba837e8c370e2494a45db8a4e004a2e6c0ab05562de2140c2811715003e0078b8a8487077c8a04237848608da2cbc90f1242196a2bac3c71b3d155e1938434821b0b441ac810c8a470b1c20844d98a7e136228ec2a906b20fd228dd4a302411366087842e8063177c170803109b1142e17084d982ae110e95993ca85e717f4140403185c2055c9598030831f191c6c640e989b22d6a018c2e102ae0f741db818f16ee1b440b98373045200e49a7840f171a2e2c15283b30db2001c4cc89a124ce22e407481210d0a2df401882d30f9209c6138934c81d3001c4d088b91332499c368804b254602ac4a9837d05e61bdc6db82e102ae012c22184a501d2525a27ec3b312e911ce9598096831f063c9e582290352069c5a681a70c02063c17084731b6e055c01c848f2a2e2d141d986d9000e0a040e789a3116e1bdc49384e70886149c0748dfc89cf0c6430f4473831e1b42149c29319c1022604486cb1fed022604490e522cd022610580892325088e0bc822280630b4c1db8030882f129420b44438bf21bd40fd427180020c4a137c7eb04e106f69e281bc829309bc0a443198b2e2d420abc31902ae025c22193ca888f075c0c2444384520edc22185750da2545c6db8b530bbe20ac223884b27264c2c0e48b4a888f20ac36885fd091e3cac4d589b11336249c003861f168a165c93082448887186c45593cb045209841db81a70bfa36dc5c68443170a) (ReplayFast.packedGroup 6 0x9740368011045e0d7409783af05a20f440b8825b104e16dc122856711a2235c42d88a5032609dc09b80f884b7050c07c420787760014019825d00da0044117824101ba001c414838301f3167409040dd90820072008c35d075e0b442f2810b0c6a1e6441382f91186232c48a928902420044120882904b5004609783d1119e0ca40b888db114616dc122821b04ea089c3968061000d001610383df000a528c30982990332000c09680f90022097411f82270dba037424982450bba01b2136c35d05a21e649af401181f2536c00840f9800a0a6400183df0c26066419794a3040e0eec370818501fe09741b1848b048203e412dc1a1000d03e641486ad01ad018e10b8409215205947ef401184b61fac1434005800a5364712801105560eec13686170d1a0aa40c24011800a0f7c1dd80110e8e02f43238198802304849308003256600141ef82070776018c20788270ab653647128f4f025a097412283631ee6077c0c7800702ca315c00890a080c70f7c82183bb07be001403180b924c2000c9598207131e09cc03c9427043a108c2ec825d048a03e411783cf04320fbc1b9806c855700141ef83bb0e8e24fca1286270331018e0c580630b7645b20a1c1c904ba01b41c18006800b0f7c8218143028e497c0a181470c6e000c1038005271208749d083710a86098c3788217842e05ac0b38f8a800b0f7c1dd8371081e212c00282aa816f090436b823e800b04840a383bb07be103c07f8005040e209c11787dd0a7e073405b42ab840e04840a181470c6e11d41208007044e08fc30183b30d7a03ac1224063830a062c968806285530f7c9878011033103e61ef83bb02e60aa4987819901f200441d185c1284d0aa61ef83bb0b7617243b6942685471c6c11f4297a4c218f2144c2d1020e52ca142d26111550a060058837048109ae33f872b0e621d0c92a41b5893201349fa40278c1a17cc24184f30369000e001802684c7000c66e4261800627e212ec00317a909160018bb28487000c28f42418006303211fc00317f108be0018c00844f000c5cf420980062dc20e4c00316ad070e0018bee83630ed41d78b62835f18a425141ad9a2a20b469841a990b2015c2a241a78c1a06cc6e48220834720a465d41578f5a0d8c884412986d60d8c5e54119855e0ab45f24117800633e2086c003104e20b46ad8c0e81eb01dc22d40e98a02161a06fc5f31be1035e0018bc5180218d45ea40d589b60b12063c00317c62e7c1548bb281870f0420a821d04b902de0018bc5085e300202ac00300aa2f1204bc4a50bf2543c97e86d3016d02560018be3181e2fe45cf882d079501b60018bc480bb50040cc83851c7101566dd8c008097000c1e483af181a2fe45ea8837056217a431c4037906e20b4664403380062e22018c5e50f3200c42dc88e1124626642ac84b9083d00c62f28799096612c418f841e805f1e1c2a6401d8006030a005c00317c5001e6078003803a06c40d483f10016527c5a1802f0242012ca5186130a162d2c5a4835900062d1c02a80df11de02fca0d803301fe18d45a94003803a06c400583f1293e00bc090804b0a162d240d48b4329462d2c1ac8003045e2d140038b5b20ea086c28988e905de14f45ac86f7041100be00e81b103522d0c959801d0362001c5ad81a900160f545a383a500622d1428e8b4b006e2d4c00e81b103522d0c1f28b4707e2527c005861724d245b40cc80e1006600bc05580bf07962d4201bc01d03622d1c1f88031168a086c83a85df03520f541d2800716b60f34a4f800b0a7e36ec3cc8431012a06bc4cf851505da248c200869b0aa62d443698427023100c600e83f1293e0f040d881a907aa001c5ad8b430016185c0188b531b2e045c15081bf021a2d2a018c01d07e2527c1e081b103520f540038b5b1686002c6dd8431133203fc93381850d0a02f405c83ff1695007600e817b0da24acc00e817b0da20ed40d6816f0016068c5a380310242000ca518b451696086c93289991b760c0a018c01d035a001c0bd80e9168e0f5c0d18157293e1b440b7800b09b22d4c018884b00da2d1410d81c7047e2d440ed803722ce0dc45a5855b048500de00e81ad001605ec0d184d916a605bc00380e9168e0f5c368949f0062212c0368b45043608fc5a885f5038e0a9c1da85e105ce089c1714031803a06b4005817b034613645a98b47000e03a42f08b590062169c5a740318bfa002c02e401d803a00c401b92b30da100de5a0800704c2055c00580e904821b445b08175094a00dc425806d16be071c38080970242528c30992c916ca0c845b6409786d22d7c0e380cd07062db406b8b64806f17fc00385df00162dcc19a80030242033402e8b6d0b4e2da2018d49f003b007401b82632566001c005848f012e09840d3926125462ddc01880ab05462dea04bc48f018e025c93092a305922d12063c0d50a422d2204bc48f048a0c6406385ff0bbe002c1804037888600761358037000e070c00e4037800e007413085f9284e0eec49f803702ae05cc00580f5034e001c5c69465052d007600e826d018e00742fc9427077624fc140803702ae05cc005809701eb0484252860f0a6604a43b282850ea1031e0039516803b0a0401b83bb018e03d41ef804b02420eec0058617003a06645a9812d0392150c5a5428182ae2d22063c0c70096)) (q (ReplayFast.packedGroup 6 0x14104816f00ca007411392b32946091417b825c803b018403288270f1e0072032c00504120724030806d020e528c12e835d0b3a035a030c0610342019208dd2b3048901960a6806500c2052c0ba800b02561b1c0e4825d012e089c1228361020611442f2811b047d053671a806080cb1ab403081a10c79018603083df0c26072400380652566528c0cc80d1041a09143b8812d04ba0014104800707be0ed42f6813d054a0534113813f0926025a0c1c71104f5053615283b70582025c1b181df10521bf413f8373117a22fc4cd88d321320ca43c882cf282504fe36c88290c82200a08dc533045d020e0ce813e80c34acc31e8061048a0efc6f886ad030a17e4055809480c3072425b825d00160d840038083021a0182041c2450016184c0ba863d2946107408d86ad04ba06fc0a68083018e089c93484ad01520e9c10d8513072a060c47485d70a7a164416a42919b6e18f2146c00b055a09120cec809033903961e4821b01ca144a13ec2b504f90a1e2b585b4847b05ac7be411386be3134622406f870a044a01ec23d067e00f4037428390e24c1a130c58b08fa1a82126cf831f0e11ac7c44243835631da120c703025e330211ec33f047a11b422f900a847b3ff42339216847716fca1741f3868651c20eac1a50005073e5e3810b1935025e12081cf171607545f28097105a304441385fb03e5025e0ea8be5012e07ce11d8b72812f07cc090824116b2025c5e380cd0479025e0f9812116b207545f281cf1716090417582051b6e2f5c6088c030f5a04cc04b423b83562d620eac1d5178e2d640e78b8b048221342d28c0304762f5c9c994a3077204845d081010daa4e4211dc1d5178e09040e78b8b0b4a300c3cc800516e62d6432688cb122a07bc0dd41d5839e2e2c0468240839f2d640b8c1cf048205c4608848703a905c60ea81f3024205c412083bb0476209c9c98bd709ca08f62d28c02847709041c18bd703ff0eec26941f38b3e09020eac19f16e505c65e38b5902e2073e0d28be482e3090442682290b5630445eb8b59033e2dcc2f992771b6e167c07f8c0302421794281853f125a1b549c6852d12422fec8e18bf0827b0edc12641038db20ecc1e382b706c250d2018c03116be067c5bb403196be040c113859f0b5216940d58b95024200c42988ba080632134306862b0be22e8471a8099172e2e645cd853f020e05bc5d18603011600c47c3411589ea1bfa081c2e1024e169411340e39052033204bc6030e12513a046c84d0205018e09e907303e500ee122806303fe0234071803b03aa025c13181c881c709741b181c8812f0f741db82d3037a0c4a046c2bf011a025c203801c812f07fc0ea80630576089c046806d038e457c1d582bf04820a9437881050476209c4208007256600cc30382e907b2038c8b081cf102625cc4d385ed1356145410488b5012d038e036826104821be4071915d0d6e1ca42ed81c281c712bc3ed843322c6117429387970f2a004c2d7891d048502360e482bb057e018c0ea81ff076e045404680e2822b0e6c3fa8ed927ee0c4a071c1d5076e0f7420781d500c6520a046c3b703fe00ec0ea8063051a209c4208007011a0974169847b06261f24141408d850e0f4c15d822707660edc15f83dd054a00146db8115023600cc1178171025e179440181cf1332268437b9267119e22e46c880e3011a08f446d80ab059e0c9495192c10de2469a046c21907020232146c3b704770754a1e41ff8576089c15f829083ab0afc20483730039018e15f82bb054a018c201829307ba0dcc11383b3007600040e281d303aa53bc036801b0c8608241b882df04ba07241d188c90511018e15d823b20e645fca3782bf04820a4c0ff8063051a312c413882925ba001a149c22705231b641204063847601b415d912920e64654a3780632422436c178925c80c70a9403181c88477071415f82bb07ba0a941488241044e1b641d980090526082414c8db7045e179440189a1117208ec11c80ab04320c349c44299876e0f7479b4293857e090415d822705220edc54181c507ba0a9479b86d90e8a268445c8867047653e4055823f09d214543a686b70a4e070a148c3b70c5a09640c28287a56622aa11bc89d113622e4463823684ef14a42f886591a8d041631f810484eb17c4a2b426386d201b20c9c05126261aca0c6c2930db21b7469c41378db2321207cc6d70db23282060c3971985023e64386dd193101ee0988133195d0056047838b07ba102c0478177002a1dbc06088dc802b023c1b98015002e01ec03881d312cd0056047803b0da605cc0ba8015008a10fc27d84ff053622aa047c08f06e60a2c15d82bf011e06342ea838b0b860e6401d86d3026e005c07c81ed150613b43324137929e04da0c6c38b02e60e6499b40f9a7fe501a047c2bf05760a4414585c300761b4c07c809900e2023c02694e7013217542e5818d0a5a2aaa07cc5cb0b8605d407c840904c618ac3f684fb0b52064c45b426382e605d44554207909e16da0c9cc8d1a1a10b20c6c2630075011600a8045073a0e2c01d86d319b504de0f690ed183d03e60f6917f183d01860038831048100460e4820701f221141dd8005006609740368011045e17dc1ae812f075e05c40d0815100c2089c0c681c721de438c17b82450fb2137a07cc0050066001c30382070776) (q (ReplayFast.packedGroup 6 0x19e0078373008e09a4031800500660efc0b9884b081e07241c88395025e0d8c0ef910b03e646a2023c2e9001d00ee0238007044e00ec04b800b05660b7a023c0070076025c005800f00c6072416f81a50066024c146403b801609740e481a5006600ec47492671b1a0a4a01dc00b075209740e481a500660d841e9806707f500463038046801f0044333800f0022002c0868280801f00ec036801100160724007822f02160d9c06b80cd0a3500ee0088666801f0044333803b04b6003c15080628077018c07e800f8022199c95982270022031c008800b00da07241b38245001e00ec04b40559b8a51f4023c2d5006500ee36c80e4801f0044005806d00c607241b382450a2623ac4cd805508a203942fb823f0da6169c02384a50a56337c03a800f017602fc0d2814300660f940e081e7032900460318005006600441dd806d1bf24e4c01d88271096210404b8007075e03c4a3e8789204626ac11f80ab116a498411386d928b903c60318005006600441dd8df9272600ec413884b00aa025c25f899881c315743ab4027804e070c42681c7116e1694046884d01e204840708b6917d62ef43cc81ef1252228443592570c9a2f342b9939317e60ee407186970ade025a078c59f003a22da073c1050c8a1f1a070c027000a22da013cbdb0386167c0e188b70b4a0fc4090802717e6180c1e6813f01e2060c0d68813135a21940709401033604b42bf8bcd0f5a15f429f8bea81c3009c5f983cd027e060c0908603035a204c4d5899b038622dc1f880f10be6169438980e101ce07ea0d6c1ad0dfa0b945d541c78daa000a0d6c13f17e1060e1f888310359009e0e188b707e21fc49db82dd107e130c078802729d504fe0e188b7098e000c0e188b7109216940d58b690bf6167c5f9812117d620b40669397177a0bac5e6413d842a2e0a09ac24d026a42fc23890c0826b11bc23690d082370d8c67a41179972067c64940eb8d9e08c206ec1a503562d72008c01100c5019e158811a80c718f407580970392019c12e8063115603740368521048a08a400382d52a0a0d8c0ef89ad11a63bfc14940dd81d60b8406e88ab00ce09740e480eb012e001c4148383052503ae03188ab0f1e18f2033c63d00c622ac10483b91bf2131404b9323000e20a41da85ed05aa00ec37e86bd2a0a08fc4d589af1132266c43388010e8a1e4436981cd00da01540e485f5012e041c0bf84a5015613ac28a8527026a070a031c06700c6025c11388ab041203ac122863d2646001c16a8829114e3712075c06701d601b431e836f04d20b9a075c26900ce22ac07581170dee18f401d861a822f22ac1138063012e019c07586d9041217b408b800b0502315ca69800713320b5424a41178db20ec4991800705aa20a494089991342499c45c881306fa09f2033c0630412089c455816f00ce045c036825d012e007406e8121000e1b8c08d411780ce09740318097044e08240058117078e0d1a033c25d00c6089c45582090c7a025c1d883df045204f40338006806b0f141e383cf07a6002c01d8007108200d2033c5ed054a04fc01d40638c7a0bbc00381c911560f7c03187a900ce0de4036822704c6071c1b8884b2726104c1c382bf069a0d3c8b8807f255e0a62033c8ab092622ac11382ef000e018c12e87ad0242184c1e98209039217b43d4884b07be0ec40b7806d020e0b441ae81c70512230c46588c70332233c46d8869133e04b41948219043605fc0ee8245007609fc115822d053e16dc136880510061c341c3822f0f22194c0ed806705c5018e42588ab07be089c177800705aa07241048063048a00ec01c806d095209741ae82d107a60ec40e38289118616dc93388cf07122054921832a80c7089c177800707ae086c42588ab07be0b540e48209076205bc153818304ba0dc40f8881505da26ac4d781dd118a216c460837b0bda16ac03681070c660bec3fb87d500c507c6104816f1156089c1d881c905de001c0c1825d06e20a9c42583df0dee16ac455801d0392089c104806d04c6041c0e381f1047e09fc2f5823683e3185c98281f10a561d4c07380e129fa079415d909300923eda0c1c2a707ae086c1ef82d502ea0d8c0ef82ed0dee0074090813305923bfc0c184ef045e2344068806d0f4a22d442d9305076e0dcc167823f0dba09c2177ce3511550bb61eb848d10290ba612282e780764d3a171d14d0fee454216fc66704ba0b7c71a800685bf002c0e48361075220b41fa829285bb4edc03c8c5685ab180c14942c98a064a9477f4293803a048211cc99b116a0ecc4028ea90471029e05380d282770efc0b982d307ce0bfc3e2873702760d3c352829318d90aee0e086c300490ade0af816521090ad62d2843a848309043818d10855f057c7c542aba3be1c8c8f042a9904e1fba14cd16522cd0a5632982dd029d01062f884a500810a4e14a813a846f0eac11b817e84ff08fc057820884f704ac03a420d82ca057c84641cf9f2605647d441bf97be06ac5b6419d8a76196c6454185978e041c0e7414d829a40ac393902e829b1c7c39990308297167c00e412b812e019641b882917cd01862989365271d012e8fa91ff08c63faa00ec01d00160724030806d02ea4acca51824504ba0194025812b0a660c841174065803a002c0e4806100da0434190859d045d0076030806d075e) (ReplayFast.packedGroup 6 0x65400980d7228a02940268599289600320cac001032a14a4001419583063eb43f69143094205840b390e123c642420c1c0010306004c0a19147093603748a2849120824ef484892c7267d060e0a1914701ce05c62d4800082af056c8484143891200046688fad0286055c00980f1228a19cc2cf85a503ca005c9fa41578286051e29880008287122434e87e108661f9c1719154827f06945c24119905232c203ec5a50b5250e2030c0010b52000442786d5000214c465982c1019601f43b38003027e04645b5819f1706000403e884f0eb6167c6d7842100c10466001800f013204640a18ffb097a3ffa0a1c4bb0982405a08cc003001e026408c8f6709723d9209fc07d026b00042d2917682330264001800f1ed501f6000884f0a6204643bb82c112de4e3c0308ca500fa167c22d41198582000465980cb0a6204fc5cc8b6b013204642d2813517ea000c084800f0286109c54181a9028e08d47be41438002000c00585071b5e067c5c14119858200046598531027e02645b5870b019616945fa80030212003c7c4859f03523b5c08c413f81320b040008cb302861d54065853102ae04fc09d9015097a3da20abc2c1000232cc5af80cb0a62169409a8b9b0006001c084800f028e12f47c381a91ff5051e7b2917b1ec5050e3aa86dd0132050c09ac7550dee000429885a5026a039407580c51ffe40342cf851082871b7409fd0210277003c00141358132000c00790190eaa405a097c0430042163a091ca8327660964466411988b6002a086c6a30395042e30480008207001c081806d120d033e9db80cf1abe315c0549354820b04645d4402788ee009a081c479004d03f635b802681f311bc01340f188da009a075c46b004d03a6234802681cf119c01340e588ca009a06ec463004d036e230802681af117c01340c7888a009a062c471004d00461698010818708340e740c1823a069a05dc19d0e7902de3f8827a808b33fc02240b18e9e036a054c5930c9d029633981b4814305640b39104812b17cc963804912f1024e2cf8000811719c472e40898b4a18943109258810700142cf81ff02a1019e090808301124f3c15280670dfa077c19940898112020c090808b0dfa32cc5e3408b8b5a16945e0408981060484168835d1a5e32cc37e8170810704843d6884d000a0c740a8812f0776121c0418089040e4aac0b8808b10520e0a045cb9110521b6489680e7225502260418121174a13942d28bae810704844268005063a0544243917906e64f3ca2f8083078638243e69530810704bc0ab406d8bc6165a033ccb3012d018e2bc800280ab03e4060404b8ef6025c135872b05561cac394873523d1011e0b98175007b03745bf819f16cd007600e8026805f1414074855f005d00ee28c80268073009c09a89930cf500d60838109199900ce85b81651fe500ae93481990dfe00ac1398692805738943a380c4803b012c63d8fe708ce47ca008c36f0d05003e04580268017128c01e8026800f10a401340018056018c00783bf02e60dbc00082ff037202c409d807f000e4dc40eb8619014a02840544007801e018c015836f006600043df8173077e0bfc169943b26fa1e7c0758e170ccd0006003800f00c600ac2a5822f0066002c16983bf02e6004411385e5105a00043c88eeb133e269449188ed003a09141f181bc803b0724019800b0a26199c0b3801d25120482000c0070066002c4168011044e003c015836f05a6018c1df9375062607140008245018e086c01a84010156350c11f4035806600ac0078063012a199c0db83e506ad0006007802b06de018c1df82d30626000401982230a5e19840a386668023003c031802b24c208fc0b98123048a0044019800b075220b435e8097006a0f943334035801e00ac169836f0b66018c8a9817302460efc761808725aa314403f8035007200041d1821f0492111a01cc3bf1de6030a01ac07f001e018c8a9802b05a60efc0b9824b0c3e4b647798741082a087474c80888067003c01582d300c60efc0b9800507b60db40198db7236a103c023822f104e00ec003884b012e179402a82bd1356089c4cd8285049602dc82983128057003c01580350452002a01ac039024200d4496899b039200ac0078063034a00cc71a82dd012e06dc1514039803a00ac0d08666806b003c03387a9007200d4148822e8073017c01540358392179412e800f006a00e4015800b07520d840d280331abe20f404b8103044e0a5c05b82b92869019e12e8063039204cc0078035007200ac033822f0bca4a1c3028033000a38d4005809707520d84081822707d609141589435052e02da033c0631b6e003a01dc229001d00e6015800f0452002c14083f905bd00ae0318007007620b40058005006609740078829012e07240978039048a0dcc41384130582089c01588bd11a2020a015c25d000e00ec007882d001620a404b8039048a018c0e48005006604bc413837308260b0411380671b6e08bc1b181df059204843db821b076617941df840f072a0e441c782a500220f4c0b988b504721b7411f85f9254600ac0558233038a01b440a86f708a501b640485a10d1607cc2f34067935a26bc46988c1010500ee003801104ba003c031803b000a00cc1b98db7045e17940238067012e0af402a8227135a498446981c9047e04bc35e8377051d)))) (q (q (ReplayFast.packedGroup 6 0x44168003019a16945fa4139828a2efca518bcf0272000a0a2c003023e2ff400081ab16d60bac6db8bcf17ea20b49cb81ba8273047c5fe8001105a0c841c18bf50b32048208fc1d51706047c5b581ab0005047e1028000823b4814001816b02ce058480990cf23c6447208dc0610821040e01e8002814f3fa47f680db014d03f690691fd01b6481206fd205037a47f2064c121034e054409387210646422a05cc5a90b3e1f5435085a901fa079205ac001016a17bc2d1856b0aba15a49dd40b58b525432055c06125bd021e0e0800080e726540aa406780e600040019277023e00141db80870b3e21349c98bd100ce2e12043c3b7000601cc04f8171010d027e00080051706167c426939300ce2f3a043c00100e632cc04b800309c6001c414884d06e6020c88a816123f901ce0008cb3012e000c93b811f22f2121c0028b8d17fa30142cf93cf010616a409084e3000e04c436b943f222501b600085a90002000c03681a517ba042c6db8bdf010e14541df916b0156037c07f807301fa14c404b40878002000c2f9862b0b5221243f3809909c6003c003809701fa3ff2036c00d16fe01b40008003001a0dac5c18db7170a17cc2cf82d702422e3441693970b522df404c84e3001e001c1b78fe680db0004001800d06d62e0c6db8b85077e45ac05580df01fe14542d4809909c6003c003806d1fce167c448836f024216f40b64073801e040a006c00d000101960438354801b149400680008097323c05a92cc801b003417583bf22d60194025859f0d1901761b5811a801b0194002800d25664ac2015c20d043500360b880650002012c02e8079001a17cc71c818100e6000c01587ed0002019400280b918be1f9c241405d80ca000402585f30c1a066c2c4857f03123904a08952902a61664671402b80ba0194000804b00e617cc0c3800300f20034a68809f0056003c7fe8fb103ee3f1a05fcfe702ca42b204fc065000217cc02e8073030e137202ec0650002012c0398003000a01fc00680bf02d6167c2d2868d132a0e7c1f2811d013e06ca025c5f30c1a0172015c00d000201cc0328005084e0324015804b017f02fca518375280a51c4082828b0cad02fe346899507ca0cf40d98105013f0a2c161402b8be6183405f832709a2027c0798145027200aa064c4830fd6081a025c065000201cc2f98187000a051c16692da801b0194002804b01822cd400640bd81b63ecc0fb8fc8814f3f9c8f980e923ed003600092c701e617cc30680a722d60e1405e83870b1201cc0328187001a16a406484fb0b3e1fb43ea87e10e8e0d3434f829d0296082c8c7414b9fae06748dd40c9800217cc3068065030e4b1c07980a722d60e342c492b3019104767ec8fdb01b63f72082d1bd1fae03a48df40a7a2d60e341c2860d0be6162496381750442029c4bc40c98be61834079807302ea047427a814b0bae2634a3492db191e1fba060c629000102f696985630181012e00092c701e645ac1c6860d0be616240398065000a120c18486e7257e012c3f3800a8097528c0ba85950a0e2cd4025896f1d721c142d193a480e702f4039874112a24b1a05ec60d280206640388385229d02e605c816b02ce3dfa05ccfd702ca429a032c001289a041428780c90c7e025c287800505960f042bf9261000604a444f80b9017a17cc0c4822107da0e44306822700ca026c12f81d1067207647eb91c70a5e36dc007845508821afc0d7418f81b63e6a082c3c10afe001444f80b9017a17cc0c4822107da143c0c7810517960ab45d3418f881a2f9a082c3c10afe001493080030252143c08283f91752077c2cf85a502420b245ef4105878215fc0029261000604a4287859f024204cc0c781df17520e0c9cb86891b6e2eba064c3c10afe07a40029261059608ac06481050572025a064c89f0c1a0f042f98189044e4984001857f01923f5c2d4800e845704a400140c9800a0dd418380c8844f41943a0819684473e0485780dd21590286882800302be02847f590b100ee4fea10fc4f7039506a60d49228843b480c06e91f88437086c911419d81ba067210dd23501ba405a10acfa101ba446a109d12102be405a106c20d01ae039c7ff420da43203c48064117822e06940d58c7e84133e240728f84840f082410380f101d63fb2104d1f51fd603e490342079fce03148fb41fba23e03c488841f382be448a0f8c7ed0d71079e06e911683cb444488c80dd1f3d07760ee80d701ce401a0eed01301e2487a09bc137246e406c06e922483b703ac07c901a83af491c0789020839f03ac07c9016839b404407c921c828748247f780f123f104de09b921b01ce400a09bc0f10285023e0478b5f0db604da0e4c1c902ca05647d041c9855e42220e2c1651ffd00d601a8b5e8387202468c41c1909a16aa0aac155089a084a0dec0dd1fed06e690391f501b647fa0dbd2fb0fdd06d606d8fe8835b018425441a9a03e037491d41a780c600020d0cb5b000220fc0e3419da3a647443fb91d4832b1fb47cb411b8226313408d4183a00a035c8084157a44e48e406e901c8287403c06b901a80270d4c00940a5a4ae4a7c31d400d82e20032009c99506a1003604c800d25b600348a580991f5a031400980f9228a03a48a387071c8a36cc4ca90e122fa159426b800310b2055a006c143228e060c7d684a10002) (q (ReplayFast.packedGroup 6 0x8e6032804100a64fd4321863f0caa1532118c0c52446030408381c6838b061c001410782da3bd40048231038a041c8614235846a48ac7ff80e9243108d611c80f901b64032118d11302be3ffa104c171000605ac0b080991ef507361048f8680d30264126813d00d2073406d80e9200904f609e9011018a48e2034c09f01820ff40348231202249140b28733012e43340c4917a84630ff4034887501aa03040748d851b0640cc7b68fbf0e6608d412c80571f2206c40ac817d1f4e2d7c11886870e4108c602b81a502da13340c485d70b0a0614118919d0eb109660c3843a849b48fc04c902701ba039c916924b02da057c0b2912521ae0a1c2b5805701e603544bc424b905230120c1c3930716103c023415782ae060c07880e72439092607480e51f0d091692080c5202508fe0ce8153058908ee0ce81a50aba08ba11cd23d01ba408211bd187045d067e0cf9241243e03e480942318ba2173c118419f833e036c07490068467027c04985d10b9e02248c386b48463157c4c6422f8bae018e1c68062833f40a406e922e811f0a0c001405580aa067c047422d82ce3e1a0edcf9d1f3203ac7cf4141a04a076c80140958282507400d809481f703ec27d84f724bd041e04084fb020d08ae5f381ab16e900f601e8b18819f066c01d4001819e0002113c275000102ae0558000817302e4000407d80fa0002091c1230001071e0e380008107020c0004095812a0002044c0890001088699e800080830104000421b84ee0002046c08d000107fe0ff8000843308ec000420f873e0002106c4870001082e2a2800080b7016c0004205890600020fbc29b000107be212800083d7131c00041e98ae600020efc2210001077636a800083b3195c00041d5a4ee00020e8d3af000107066bd8000837b45ac00041bba2f200020d9d2e7000106c69638000835f4e3c00041ada57e00020d4c62300010696310800083471664000419d8bde00020cdc8490001062e3068000831314dc00041878a5200020c0c84d000105ee315800082db189400041558be600020a9c5f10001052e39281a0828b05140a5901d01d6409a0a5c0f901e2492a0a2d22d200a0314913413d81ca03a480e40659a8e0002031c1710132000431485c1271e000403280630b4a049c0b880b70e42069c0078d4c80cb0004314839528ea00042d480b7000218a42e0938e80c70004314839500c651d4a3180010b5202da031c0010b4a00042d480010b920e542e0818b0312013c9b481990cc61fd41cd80750b3e048403189951326116c29885290c7e026c00180650646025c0a28e3280c700042e0818b01aa01d42e483950312013c31493690332198ca658ce3024204f40319393081e10443f6805900c20c8c04b81e5028b1ccc71b413d800201d43f8813d028a000c5ad85370e4905160a2815f0e2a083c0f2413d872a0e6c3ea87ed069e017409e41459ada35d406d8d668223175c0698110807f000403a8827007d04f67668d6101ba3b2209cd42b0001047e191812082334e3400041138c5e0002087d10f222e036c88f405d80ba044a083c4f7269500de01b81a3197900ee01d80048203227c00040cb8f720b6a064c993002e50ca05ac0d71f3501ee099811900f502be7d481611fed02960b08fea807700ec04b408783ba06a2018c0010b4a00c404380af17722f4405280970002001400186d7020206ea057c087014a05ec0938721000215cc04b884d000a4e4c1dc80cb0cca1bc481c90db10521bb2043c08700020234018811f16f902960188001109a018400180af011a07ac05240af813e00040018031000a06b45e88bb924b62e4c1b280a5833e2df2018c0010b4a00c4052811f1709029601880c9000205ec00285a5011a30140d880a5012e20a4700899924ce36340dd40a5800202342d2817b000a0d942d48b9b0196026400181270e4202bc05a403180060004052808d01922134018809702f6153c0938109000a17ac0d886d704da2f2441490db01364acc9bd8ba50dfa4372018c17b00020294046854f024e0424002871d06ca16a406580990062253405ac00f1ec500c60bd925b0061029600080a506e602d400180050b520c7400080070132167c090815102664404071c16b1f31033e2cf8395072613cc04440a58192000c067879906ba0b441d6800502f605bc326819f1186231c5c6899f07a6029445d88db027a025c10c83b900c22232067c19f16f5032618e817b000218c404981210452047c067854f01c62dec3cc810f00060c6c09380c906d204cc3e7908281c7153c00083e10996182c6d7929b22da0fcc09380930e8e13fc2d4898b056a00e2067c003000a08a408f8001013e2e140ba884d0fe2182c0678bc102f6041c1ae81271c6a025c312826f0b5200ec858409f8b4a0002002c09f177e038c5ee806716d600145c1811f833e000a071c00503aa2e0a04fc003000a2e0c000809f17fa067c5b5811f090e2f7204fc0051706038c4168bdd033e2dac1dd809e81c700145c180e3034a2f72071c001037600145c180010706067c5e781ff16d50016000813917ba000c0a28bbf000a2f3ca5181210b4a15cc0d68bf517fa038c04b4005828a2efc001835d05a204e45ee800516d600042d2809317ea04840f794370c7505160008139011a2f7209cc139024205145df811f17fa) (ReplayFast.packedGroup 6 0x67c03d80b905f9020635a807f044605ac7c48f8301b63e1203fc06310e203ea03dc13100f500e601c801080fb010c0a8834924e61fba032c14b00ca47fc062920080cb03a40739206807300e4242815b02d2039c88140459f3e03947ce40398022052c242815d1f3e03947cd400f8126003a008c1cd0282432407390d0801f02dc0868039146e01143f5814d00fa003c001806500fd003e04f80390102004403e81b1008a0dbc05b810d146e003c39081cc80fb00e405b810d013e00fc03e4045807e027c05b810d0072011403ec2c5047e042c0f780790159011604f80b7021a00e40408011146e06c403e8065008901f6001950d0e4207340a0816b216501960cd821902a607ac275804300f9011601c8a370102027c00880b7007e0434035813d035207bc032820b00f20114182804306620f940659186827b077403540ad80a613549fa80ad0c8603b205bc09f007204f40408011146e07243f5819b03ee01ae001803b00d602da0e4c09f007204f410c81b8827f01f46f2813e8373042c284401190ea0a1c11283bf002105f62eb80a9931a02a43f74141839a092406290c6827b49d428888710382461c0a9803f0a0904ee0f4808081e704f4925902701ce48fa040c093010200e404f8747087650e403240818072027c02982c527ea190c8c3803f01260204270818b02a102060ba815080734bcc04f800b24ea21c48c38039007e010201cc00b0b1a0434079899510e202040e58039039200ec0cd877f0eee01844b78247049e094c7db833707460f94968867906e900e609d800b0b1a00e400589951f96405410082068073002c2c6810d203211340798e17001a051404f80030fd61f9480f8141101200e41b8822a80733fec040858d25a24d9c01c94b90aa23d9c0be8c9c81e7002c2c680f302a21fac1b881b8839307246ba80eb1acd072606280f11de106e608c8155007903ce005858d0cee002c2c6809f24ea461c438803f0082081c04080f30072059c00141b583b607ec07c80c5221d02d605a8f98834706d47f3419d81ce03a488f414d833a09140a680e720510676926923b01d2407a0a6c0e50489052e7f58fe901ca3fb209fc043031605ea070c1b901c2035c0759200826b0c5418b83bd22d103868fb80e523e5034e0a9817a816f08b47f5406b82ca05ac858402b8066059c7c7400980d6034c05b802b001245dc742805300c9002609f819d00d604d407380b70056034c08c93bd21a63c8400481a901c206c499f9058827f04d406980b700d600ac0048f0f277a157486581650082000a070c05328663a1407084e0826b034c09a87e7205d04d609a80b700d635e4069802b001204fc413813502a601ac2e3817a827f014c74280e1008104d605b806b005604d4069c06b016e034c806901701ca4082069c0d3018a039c91e40d3a48e03a491a406b816e01ac0698235027e0712064c16d034a032209fc16d034a00240b2813f019345ec2b584db099a0324117413fa1aa03a486540d381a602dc03581c502d61fb410e403180622d7206cc0030312052a069c673092203049de809f0fda06c421c8875042e06240f881a702961c8486d40d18ce6061c21c407f834e052a035cd79001206940b6818700060534810806b09e61fb42eb82330c8621ea035d02b00d6061c001814d204204fc7ff8147018240bc0d28d790012025c00280070fda3fbc10b83f701a62f7c202824a80d702dc0c38003029a408409f8fff00d608540b0821080d7061c001814d204213d47bc80b7201a034407987ed1fde068c7b5809d00d63f3c03f809324bd01ae035869104f2036444288af06c607820d1c14d2042030481784ad030e000c06881a30e5e3f7c3f680f312ba013c012807f1eed068e0a38096829b061c0018147018235e405b80090d5e08d48bd81c9032213cc0a6419182da06942eb823b0d52190c21c413fa77a03463f682168193015c07b89792a4d02de06480b701a204fc81080c1028e13e40a6c14d012d03ee0b680fa827f05b400480f91e6a04fc07dc08101f6096a09fc0f903e6109c083800281a302dc06481cf03ad02de068814709f202dc06081a3205e074409540b7816e030406840b7819203442138107000a001c0c8869d016e04fc0e8c0d109f2068c0648427020e0014003809f0b2a1fb43ea8c05034e222424e413f801201d410f912b02be069a05bc4fb028e002405b821f013e4f1c5ef813f0005068e3ea805a832305b4068c0c9084e041c0a1819d034603242ca8fa101a23de4049842081a303440c893c7170a001c00241a38192109c08380f10b2a084c00141438fce0462083c153030e515a064c0090462041c0648187044e129408581530a92161c11c40c984620324083cf351dea19cc0fe40c98012050c278810703a2395406441078286041c001414383460934118922b0b2a444c00181630fda050a0d1ce55034603264ca80c903e9068e126823108ae1c140d1917b000645dc86a815b224509361188fff204219cc1268439087a005c12b424d8ce635e400480650082014c2ae93f4846308c47ff824d0b1a09648bd81c90005096612685811af20024020424d9af21abc004824d132a39540fa42318462003c12c425b821613c41174259818a002400181871e4209642c0804084b3002400181871e42093611c855d0081))) (q (ReplayFast.packedGroup 6 0x440406e8194804303040b58fa5004202ba019c1470002024c09080c1005a000c0b8815902c2057c01987d5006a01342bb811d008242ba026c0c10002484c02090b8806b3fa42bb8ff48067000c0af816102b2051c060802d002a00040b88033006a029c020c093024204c4a65804100e24f1c0f48036806b00d485740418126048409994cb00e24f1c5eb88370a2d00d685980db215900ce00180fd023a058488a80db224d00b6000802d0006011c0198093013e01340208034809b05c401680330002000c023814700c6024c04f8041008b1b14044404189ea4d2c76b806d0cc500e603180930cde47ac37586cd011100ce016802b00020304001801502e2027c01c87e10faa00cc0b3816b1f263e3c7c18f9107ee0084058800500b63e3400381c2804305c40104033805a00ac0018171002a00e43f080330182037c11187d5013e02fc0b28551008202c401040419fea016c7f88809180900e6040816502ce029a01ac06302da06940608093013e02a4117402d82e20264016402fa16242b406b90ae805b00b400a800b0fce086405881b8805b05c400a800b0fce021c3f0813700431fdc004401f808a3e6a00cc19d2232031488b4015803e05c4049809f0032032400a8021030e000c21586b48043018c0b681a500864fd421d8643099a03b200ac01900c605b40d280c1003e05c4049809f002a0f940cc89a9004200a4266817c8053018c27a8190804305c404f80d0802b00640b8809f01a205c400c81a50042007c064809f01aa06c41fe801510ea00040498029005a1d1c0cc86b500de086c001402d803205b406081710126027c9fa927308761fbc26683c30ada4edc16e94ea805349a49e3948503b20e3c037874728324ac4161805d0209008602680a2803305c400c818b0052008409d93b68043027c0498171003e00640168021031600a400a8875000200bc026874700ca06641c7838506220172017c09f012605c400c8021007e00549fa843b03d6082c0a9818b09aa1bfc1f4936f03ed00b60c5803f10ea015c2b8885927ea50e4321802d24a21382016c1531f6a077c1c29531037a049a010c019031600a40b88020805305c404f87e701a645da010c18b07ca003c0cc4019813e05c400c802127ea190ca1c820f007e007c0498121005a066c3e881a9005e008c0488009041600540b8809f00423a1407992730126007c01f820f27ea190c0178029004649840aa84d5015a044409c80390b8a068404b87ad0db230d2017c02102aa25e42a684e0805b044c00c402180a6015c0d8401f82e605d400cc0010079005600c80150126027c0b88511003e005c9da8e8528721fbc2868238803f0054049809f02e214440a9899308b64e7c325863f038200b4133850500ea14e4154401982e2027c43a8093090226540f640158126027c0b885110fa20772000c1710126027c0c0801f29b200d4010800110ea144402781d5002a1fbc18b804104c21c843538017287201646f58238802b14440a993b524e619f49cf801b0a720704017801500310006010802b003e00040b880590369013e0108035030205c4049809f10ea099c2b8804e804300d40d98061030200ac00f80010126069c0b8809f0faa10844c9805f0042044c76b402183aa1214010803a80b3007ca6c8093034e0484191804182e2024c01a899503660184015801f0002069c04f83db03fe01cc1a8834b239e049c1cd82d9090a51a4020803a806b06cc03081810056007ca6c80010126069c0b8809f00b2021c00587d500be055c090803500ce01ec0ff876280cf019c88781e71f39019e05a80e701e2443201ac01d090a00d40338169016900d60b1803480b306cc03081810056007ca6c80010126069c0b8809f10ea01643ea93bd03e2017c0ea848502920484390806700f60f6c38c4067a10a039c7bd405982e2027c43a81810056007c0008093034e00e402b857127ea013e3f7804f03fe08341e1404f824e4d141db8eee8043005c742820b0382041c010873b0d3100d62bb815d1f0900ae0b88098803f05c404c8083000206040b88093013e0864055804f024e01ac0a9817b031605449c983b9025e06b409f84ea80030604055841300ce0ee416392b3012600040a8804300ce0ee41c28387009e05c40e9801f069a1f542f3401f80ce0ee4000804f0126010c0e980ab0302104c1638083025e0544090809f024e05c404c807f034e0d2491881e3255e053c07780590fc23a146b78009006a088c11e816b1ede00ac7c68f851ec63e447c187850d1e1b24063809d003d00d60c286d900690166000809302a20d24041809f009e049c0b88181013201fc0d387ef00fa0162033c0010302024c207939307be054202cc1710102059c0b281a303f1013e0c08093011a16ac0a8400182e202640c0809f02e2069c0ee841301561ad400081bb009e025c033800519c6016436b8008800305c40c0809f0126069c0ee86b510b202ac0318125024e0edc114840f071e0e441c980b7010a022c3f0830f0f3e0004044849d09e212ac034819f0dd62024132818d001102160c081a70d6a027c09383b7081e0e3c0b881dd082602ac7159413010a032e00480b9812e1b5c00240b78302024c0d386b5013e049c1db840f07260e3c09082290b563b5c0b881dd10b25364055816d0faa1f34a09952704b6) (q (ReplayFast.packedGroup 6 0x4004404822a802f5364018401580021fb40048171001e06d43f5815f038d003e00480010fda05c400740138032007a001c003001b054c00480010fd60462004c09f012605c4006809902da061c0a380150012005c12a91eb0136040422d8ed70046023c009401782e2061c0a38099019500260b88187028e02643788665001100560498171001a061c00a80990046116c0a3809b019500560b8816d001a027c0498099030e069400a801704b6051c2a686430ca21bac065401782f205cc0bb808f1dae009200ac14709e2061c00d80172392116c117863f0c9253743b786ee8027153412d400d82e2026400e800d038a0054010800104de027c0b88875005a06943f587ed0126009c009833b067a49a40148189025602ca013c0c3028e04aa010c00102e2024c04f83710026536200ac09f02e203540d883fd0012000443a87eb007a069c00a83b9004201bc08d402182e2027c1fe8009030e02e200ac187028e0152006c01d005a05b40d280010fd61f943ec87ed02e2024c04f819f004e048438b81b1027200541c38069001a008402192f1045e461c14a807903de5042013c0010fda1fac0b8819f002a00740d280010fca1f643f681710126027c0348027007a09bc019836f07ca066419e8721005e428c86482031f0900ce09081bf006600bc0848b750f5a2d92017c02f01ba03a48604033806643247c280f9217900ce0b2900f0aa23fe2013c0010fb21fb40b88069003a018c0b681a501260dc409080330043008415b802702b23e12019c151131e0f7c08a402f9f12036c7c1402d8002024c0ba8173007a069c1b88151260d007600087eb0fda05c404f801d033e00540168173008e0dcc093402d80021f643f6817101261fac00e819f002a01a4090802f004200b4013402f8002024c04f802f06de218c968800d1dad00be0938663001a4dc2016c09300021fb43f58171003a067c00a8121013e057c098900b1ff200b41b881e906de049c0068037170a062401a402d825a00043f687eb02e200740cf80930242069404f8133005e0dcc0198189005a04ac137803c80670c1c03681031dae02f46bb804a805f024c0008121026604c40968171013e0dd409394d9170a00b40038240805b018c0b88093031249845eb87330012133c3228088804f44647cd80f9221900862bb81e501d2036c7cc401d84a2032200ac1a701b1004e0b681a50e8e05449fa843b02ea190c2668236800300040c3800100261f9c0ee401382e2024c00a801300162654000809f1f6e3f0c33584a50245004e0098077000201c40f7401382e250740008153002a4bf2000c01502e2000c00e802d004200040b68039002601dc9fd81610006056405090b301d642b2009c161040d0006019802d00420074001800102e2024c04f803b0026011c01780268027000c0908133026201dc009809509f64f1c1218516804f00ec016801d004e000a01dc03b0fa2046201ac007006900ee01f8143008205c4016801500060084103816300760292020c171012600744ca802d06a200cc0108003013e047c07a864b021605d40cb85050af6512a01fc19b035d00d601a8cb4806705c4031803e805b05c400e807f0b2a003a010c01d000605c4049809f004200b481689930072010401981731dae064a020c0631c5e03c46a8403982e2024c00e89950faa0d444c9902d0006000404f81551dae04a40284033805a1f9c085817b005f00740b88093205a000c35a84f1028e0112016c01d000600540b8802b036a009e06086b50306018c0b681a50182024c04f84f104b6022407b9469036d00860b88093003a265400a910121ea008410091108043024c001902d01c500760b88015005a008400e809900cd00760198021005a000c0008093005e009c01c801d022e1f9c3ea801502e204c40998041035631dc0f4835119061ce44168086803b00e401380330faa00b40018015013e0124020801d0ac2049a024c093024100e60498121007200760b88001002a000c010802b0252007201cc0030262009c017802d08fe000c0b8809f170a001c0d58c7c804f00bc01987e70faa1f84010802d000600540b88093013e08140908131170a009c0038241006a0d442e28087019a1ce4a1d8ca8804f00cc3f38021040a027c0018093024204c45c287d5005a00540b880270482179401c4027802a1f540498121008203fc3f38205013e04c45c2853f0d5e05c42f18555124a242c04c8026808301042bb91f302ba42f2020d1fb02ba431201cc53f0d5e0d442e280390aaa249448580270e7204e2013c01d02ae058c2bb8026807303fc09c402f80661f9c01080030002024c0178205024204c45bf402f82e20054001802d004200cc01c802f0fc200540008171013e03fc0ae80bb003a04d41c79042805f000c0c58161032e0074017807127f500e60108003002a00040b8809f007204c428b8b8518f232d40f4853f021205bc2f58007197a1554301891f12520ed447088a102c205fc25a91f48073000c0008093022d00d612081e9105a3312019c0150042002c016817101c200e4024800302c2043c067800b0432512c1104021805a000c00a81710066008401580348073000c0b38208806b079401a816b031e3e6201ad10301d23e5a010c0330002000c0238147005a00540b887e100561ad401c80212206) (ReplayFast.packedGroup 2 0x10fd6071c001800900021fb40b88093013e00ac006851110b2003c00881590025000e0b8809902e200043ec80090fda051400587eb0126027c00781b5002a000c085811903ba05540908131002e00f4002826f032e141c0df8007200e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38516 : (runProg 6 (evenMask 217) (s38516,get4 s38516 0) p38516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R Z3181 u61 61) 62),Z6844,(R u1 Z3 1)⟩,⟨(R u20 Z998 20),(R (R Z4034 u8 8) u72 72),Z7699,(R u20 Z998 20)⟩,⟨Z1641,(R (R Z4884 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u45 Z2386 45),Z6198,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3385,Z7169,(R u65 Z129 65)⟩,⟨Z1172,Z4213,Z1172,Z1172⟩,⟨Z1848,Z5069,Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,Z3647,Z7343,Z460⟩,⟨Z1341,Z4553,Z1341,Z1341⟩,⟨(R u103 Z2016 103),Z5613,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z714,Z3847,Z7540,Z714⟩,⟨(R u29 Z1477 29),(R (R Z4774 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2217 108),Z6020,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2892,Z6753,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3260,Z6869,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4086 u76 76),Z7742,(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2466 108),Z6246,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3458,Z7216,(R u65 Z226 65)⟩,⟨Z1198,Z4316,Z1198,Z1198⟩,⟨(R u108 Z1864 108),Z5213,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2612 113),Z6454,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3708,Z7372,Z505⟩,⟨Z1369,Z4618,Z1369,Z1369⟩,⟨(R (R Z2053 u8 8) u39 39),Z5749,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2842,Z6612,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z780 16),Z3877,Z7576,(R u16 Z780 16)⟩,⟨(R u93 Z1498 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6060,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z2986 124),Z6774,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3297 124),Z6947,(R u1 Z42 1)⟩,⟨Z1121,Z4130,Z7786,Z1121⟩,⟨Z1763,(R Z4972 u76 76),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3540,Z7251,Z292⟩,⟨Z1242,Z4370,Z1242,Z1242⟩,⟨Z1943,Z5279,Z1943,Z1943⟩,⟨(R u124 Z2665 124),Z6489,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z538,Z3758,Z7500,Z538⟩,⟨Z1396,(R (R (R Z4733 u8 8) u72 72) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5930,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2858,Z6670,Z2858,Z2858⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3980 u8 8) u72 72),Z7638,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z6108,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3034 124),Z6805,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,Z7054,(R u1 Z90 1)⟩,⟨Z1144,Z4174,Z1144,Z1144⟩,⟨Z1821,(R Z5017 u76 76),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3594,Z7308,(R u103 Z341 103)⟩,⟨Z1307,Z4454,Z1307,Z1307⟩,⟨Z1968,Z5480,Z1968,Z1968⟩,⟨Z2763,Z6528,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z571 16),Z3813,Z7518,(R u16 Z571 16)⟩,⟨Z1419,(R (R Z4754 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u108 Z2166 108),Z5988,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2876,Z6712,Z2876,Z2876⟩⟩,⟨⟨Z962,(R (R Z4009 u8 8) u72 72),Z7674,Z962⟩,⟨(R u93 Z1583 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2333 45),Z6152,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6825,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3216,Z6848,(R u1 Z8 1)⟩,⟨(R u20 Z1002 20),(R (R Z4047 u8 8) u72 72),Z7707,(R u20 Z1002 20)⟩,⟨Z1650,(R (R Z4890 u8 8) u72 72),Z1650,Z1650⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6210,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u20 Z151 20),Z3417,Z7183,(R u20 Z151 20)⟩,⟨Z1179,Z4220,Z1179,Z1179⟩,⟨(R u108 Z1852 108),Z5106,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,Z3654,Z7351,Z472⟩,⟨Z1348,Z4562,Z1348,Z1348⟩,⟨(R u103 Z2024 103),Z5637,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2818,Z6578,Z2818,Z2818⟩⟩,⟨⟨(R Z720 u80 80),Z3853,Z7544,(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2222 108),Z6028,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2933 113),Z6758,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3266 62),Z6873,(R u65 Z28 65)⟩,⟨Z1095,(R Z4096 u76 76),Z7747,Z1095⟩,⟨Z1723,(R Z4923 u76 76),Z1723,Z1723⟩,⟨(R u108 Z2478 108),Z6256,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z244,Z3496,Z7233,Z244⟩,⟨Z1203,Z4332,Z1203,Z1203⟩,⟨(R u109 Z1906 109),Z5238,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6462,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3715,Z7390,(R Z509 u76 76)⟩,⟨Z1381,Z4678,Z1381,Z1381⟩,⟨(R u103 Z2058 103),Z5770,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2846,Z6620,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z787 16),Z3881,Z7587,(R u16 Z787 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z4815 u8 8) u72 72),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6068,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z2999,Z6778,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3307 124),Z6951,(R u65 Z63 65)⟩,⟨Z1127,Z4136,Z7804,Z1127⟩,⟨(R Z1788 u39 39),(R Z4984 u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3568,Z7259,(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),Z4394,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1948,Z5309,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,Z3763,Z7504,Z556⟩,⟨Z1406,(R (R (R Z4738 u8 8) u72 72) u76 76),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2864,Z6676,Z2864,Z2864⟩⟩,⟨⟨Z908,(R (R Z3990 u8 8) u72 72),Z7644,Z908⟩,⟨(R u29 Z1555 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3079 124),Z6809,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z7085,(R u1 Z100 1)⟩,⟨Z1148,Z4187,Z1148,Z1148⟩,⟨Z1828,(R Z5038 u76 76),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3614,Z7312,(R u103 Z345 103)⟩,⟨Z1315,Z4486,Z1315,Z1315⟩,⟨Z1973,Z5544,Z1973,Z1973⟩,⟨Z2776,Z6536,Z2776,Z2776⟩⟩,⟨⟨Z579,Z3818,Z7522,Z579⟩,⟨(R u20 Z1427 20),(R (R Z4758 u8 8) u72 72),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2176 108),Z5993,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2880,Z6725,Z2880,Z2880⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4014 u8 8) u72 72),Z7678,(R Z984 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6168,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3096 124),Z6830,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3234 u61 61),Z6854,(R u1 Z14 1)⟩,⟨(R u20 Z1006 20),(R Z4062 u76 76),Z7726,(R u20 Z1006 20)⟩,⟨(R Z1656 u80 80),(R (R Z4900 u8 8) u72 72),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2420 109),Z6218,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3433,Z7203,(R (R Z189 u72 72) u76 76)⟩,⟨Z1184,Z4231,Z1184,Z1184⟩,⟨Z1856,Z5141,Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z6438,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z482,Z3674,Z7356,Z482⟩,⟨Z1354,Z4576,Z1354,Z1354⟩,⟨(R u103 Z2028 103),Z5674,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2822,Z6586,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z729 16),Z3857,Z7555,(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨Z2946,Z6762,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3273,Z6880,(R u65 Z32 65)⟩,⟨Z1108,(R Z4106 u76 76),Z7761,Z1108⟩,⟨Z1736,(R Z4932 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2493 49),Z6270,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3506,Z7240,(R Z268 u8 8)⟩,⟨Z1210,Z4342,Z1210,Z1210⟩,⟨Z1925,Z5257,Z1925,Z1925⟩,⟨(R u20 Z2635 20),Z6474,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z519,Z3722,Z7490,Z519⟩,⟨Z1385,Z4693,Z1385,Z1385⟩,⟨(R u103 Z2064 103),Z5785,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2850,Z6628,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z796 16),Z3885,Z7618,(R u16 Z796 16)⟩,⟨(R u29 Z1508 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),Z6080,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3021 u60 60),Z6796,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3314 u126 126),Z6966,(R u65 Z67 65)⟩,⟨Z1135,Z4147,Z7810,Z1135⟩,⟨(R u103 Z1797 103),(R Z5001 u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3574,Z7266,Z300⟩,⟨(R u29 Z1255 29),Z4406,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5455,Z1954,Z1954⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨(R Z561 u76 76),Z3773,Z7509,(R Z561 u76 76)⟩,⟨Z1410,(R (R (R Z4742 u8 8) u72 72) u76 76),Z1410,Z1410⟩,⟨Z2156,Z5968,Z2156,Z2156⟩,⟨Z2868,Z6684,Z2868,Z2868⟩⟩,⟨⟨Z929,(R (R Z3996 u8 8) u72 72),Z7655,Z929⟩,⟨(R u29 Z1565 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6814,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,Z7090,(R u65 Z115 65)⟩,⟨Z1155,Z4198,Z1155,Z1155⟩,⟨Z1837,(R Z5053 u76 76),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3632,Z7320,(R u1 Z408 1)⟩,⟨Z1323,Z4510,Z1323,Z1323⟩,⟨(R u103 Z2004 103),Z5571,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2784 u126 126),Z6548,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3825,Z7527,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1446 124),(R (R Z4763 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2182,Z6000,Z2182,Z2182⟩,⟨Z2884,Z6734,Z2884,Z2884⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4023 u8 8) u72 72),Z7687,(R u20 Z990 20)⟩,⟨Z1606,(R (R Z4864 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6182,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6835,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3245,Z6859,(R u65 Z20 65)⟩,⟨Z1042,(R Z4074 u76 76),Z7736,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6230,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3452,Z7207,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1192,Z4240,Z1192,Z1192⟩,⟨Z1860,Z5161,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z6446,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3690,Z7364,Z495⟩,⟨Z1358,Z4605,Z1358,Z1358⟩,⟨Z2042,Z5737,Z2042,Z2042⟩,⟨(R u103 Z2833 103),Z6600,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z773 u80 80),Z3873,Z7565,(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2269 108),Z6052,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u62 Z2965 62),Z6769,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z3280 62),Z6912,(R u1 Z37 1)⟩,⟨Z1117,(R Z4118 u76 76),Z7774,Z1117⟩,⟨Z1759,(R Z4957 u76 76),Z1759,Z1759⟩,⟨(R u49 Z2500 49),Z6278,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z281,Z3531,Z7246,Z281⟩,⟨(R u20 Z1219 20),Z4354,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1936,Z5262,Z1936,Z1936⟩,⟨(R Z2649 u60 60),Z6482,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z533,Z3737,Z7495,Z533⟩,⟨Z1391,Z4708,Z1391,Z1391⟩,⟨Z2073,Z5813,Z2073,Z2073⟩,⟨Z2854,Z6660,Z2854,Z2854⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z3975 u8 8) u72 72) u76 76),Z7631,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6088,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3029 124),Z6801,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,Z7011,(R u65 Z71 65)⟩,⟨Z1140,Z4162,Z7844,Z1140⟩,⟨(R u103 Z1809 103),(R Z5008 u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3579,Z7285,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z4432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5474,Z1962,Z1962⟩,⟨(R u62 Z2749 62),Z6516,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u16 Z566 16),Z3795,Z7513,(R u16 Z566 16)⟩,⟨Z1414,(R (R (R Z4747 u8 8) u72 72) u76 76),Z1414,Z1414⟩,⟨Z2161,Z5980,Z2161,Z2161⟩,⟨Z2872,Z6700,Z2872,Z2872⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4003 u8 8) u72 72),Z7662,(R Z933 u84 84)⟩,⟨(R u29 Z1569 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6819,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,Z7107,(R u65 Z125 65)⟩,⟨Z1167,Z4206,Z1167,Z1167⟩,⟨(R Z1844 u44 44),Z5062,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3641,Z7331,(R u65 Z446 65)⟩,⟨Z1330,Z4535,Z1330,Z1330⟩,⟨(R u103 Z2009 103),Z5593,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2789,Z6556,Z2789,Z2789⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3830,Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z4770 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2210 u44 44),Z6012,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2888,Z6743,Z2888,Z2888⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4029 u8 8) u72 72),Z7692,(R u20 Z994 20)⟩,⟨(R u16 Z1626 16),(R (R Z4871 u8 8) u72 72),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2364 109),Z6190,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 Z3175 62),Z6839,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R Z3182 u61 61) 62),Z6845,(R u1 Z4 1)⟩,⟨(R u20 Z999 20),(R (R Z4035 u8 8) u72 72),Z7700,(R u20 Z999 20)⟩,⟨Z1643,(R (R Z4885 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u45 Z2394 45),Z6200,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3386,Z7177,(R u65 Z130 65)⟩,⟨Z1173,Z4215,Z1173,Z1173⟩,⟨(R u108 Z1849 108),Z5072,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨Z465,Z3649,Z7344,Z465⟩,⟨Z1344,Z4554,Z1344,Z1344⟩,⟨(R u103 Z2019 103),Z5618,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,Z6566,Z2815,Z2815⟩⟩,⟨⟨Z715,Z3848,Z7541,Z715⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4775 u8 8) u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2218 108),Z6022,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2893,Z6754,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3261,Z6870,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4087 u76 76),Z7743,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2467 108),Z6248,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z7218,(R u65 Z227 65)⟩,⟨Z1200,Z4318,Z1200,Z1200⟩,⟨Z1867,Z5218,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6456,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3710,Z7383,(R Z506 u76 76)⟩,⟨Z1370,Z4619,Z1370,Z1370⟩,⟨(R (R Z2055 u8 8) u39 39),Z5754,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2843,Z6614,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z781 16),Z3878,Z7577,(R u16 Z781 16)⟩,⟨(R u93 Z1499 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2279 108),Z6062,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z2987 124),Z6775,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3298,Z6948,(R u1 Z44 1)⟩,⟨Z1122,Z4131,Z7789,Z1122⟩,⟨Z1765,(R Z4979 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6352,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3563,Z7252,Z293⟩,⟨(R (R Z1248 u72 72) u84 84),Z4374,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1945,Z5281,Z1945,Z1945⟩,⟨(R u124 Z2671 124),Z6490,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z550,Z3759,Z7501,Z550⟩,⟨Z1400,(R (R (R Z4734 u8 8) u72 72) u76 76),Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z5954,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z6672,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3982 u8 8) u72 72),Z7639,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u126 126),(R (R Z4832 u8 8) u72 72),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3035 124),Z6806,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,Z7082,(R u1 Z91 1)⟩,⟨Z1145,Z4175,Z1145,Z1145⟩,⟨Z1822,(R Z5020 u76 76),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3595,Z7309,(R u103 Z342 103)⟩,⟨Z1309,Z4466,Z1309,Z1309⟩,⟨Z1970,Z5499,Z1970,Z1970⟩,⟨Z2764,Z6532,Z2764,Z2764⟩⟩,⟨⟨Z573,Z3814,Z7519,Z573⟩,⟨(R u20 Z1421 20),(R (R Z4755 u8 8) u72 72),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2171,Z5989,Z2171,Z2171⟩,⟨Z2877,Z6714,Z2877,Z2877⟩⟩,⟨⟨Z979,(R (R Z4010 u8 8) u72 72),Z7675,Z979⟩,⟨(R u93 Z1590 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3093 124),Z6826,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3228,Z6850,(R u1 Z10 1)⟩,⟨(R u20 Z1003 20),(R (R Z4048 u8 8) u72 72),Z7718,(R u20 Z1003 20)⟩,⟨(R Z1653 u80 80),(R (R Z4893 u8 8) u72 72),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2411 109),Z6212,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3422,Z7185,(R u20 Z161 20)⟩,⟨Z1180,Z4226,Z1180,Z1180⟩,⟨(R u108 Z1853 108),Z5116,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z3656,Z7352,Z475⟩,⟨Z1349,Z4567,Z1349,Z1349⟩,⟨(R u103 Z2025 103),Z5649,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z721 u80 80),Z3854,Z7545,(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z4780 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2223 108),Z6032,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2934 113),Z6759,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3267 62),Z6874,(R u65 Z29 65)⟩,⟨Z1098,(R Z4099 u76 76),Z7754,Z1098⟩,⟨Z1733,(R Z4924 u76 76),Z1733,Z1733⟩,⟨(R Z2485 u80 80),Z6258,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z247,Z3500,Z7237,Z247⟩,⟨Z1205,Z4333,Z1205,Z1205⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5247,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),Z6464,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3716,Z7391,(R Z511 u76 76)⟩,⟨Z1382,Z4679,Z1382,Z1382⟩,⟨(R u103 Z2059 103),Z5775,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2847,Z6622,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z789 16),Z3882,Z7592,(R u16 Z789 16)⟩,⟨(R u29 Z1505 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6070,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3011,Z6793,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3308 124),Z6953,(R u65 Z64 65)⟩,⟨Z1132,Z4138,Z7806,Z1132⟩,⟨Z1789,(R Z4985 u76 76),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3569,Z7260,(R Z297 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4396,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1950,Z5434,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6498,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,Z3765,Z7506,Z557⟩,⟨Z1407,(R (R (R Z4739 u8 8) u72 72) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2865,Z6678,Z2865,Z2865⟩⟩,⟨⟨Z926,(R (R Z3991 u8 8) u72 72),Z7646,Z926⟩,⟨(R u29 Z1556 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),Z6810,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z7086,(R u1 Z101 1)⟩,⟨Z1151,Z4188,Z1151,Z1151⟩,⟨Z1830,(R Z5041 u76 76),Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6397,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3615,Z7314,(R u103 Z346 103)⟩,⟨Z1316,Z4487,Z1316,Z1316⟩,⟨Z1974,Z5547,Z1974,Z1974⟩,⟨(R Z2781 u126 126),Z6538,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3820,Z7523,(R u16 Z582 16)⟩,⟨(R u20 Z1430 20),(R (R Z4759 u8 8) u72 72),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u108 Z2177 108),Z5994,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2881,Z6726,Z2881,Z2881⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4015 u8 8) u72 72),Z7680,(R Z985 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z6170,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6831,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3235 u61 61),Z6855,(R u1 Z15 1)⟩,⟨(R u20 Z1007 20),(R Z4066 u76 76),Z7732,(R u20 Z1007 20)⟩,⟨(R Z1657 u80 80),(R Z4906 u76 76),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2421 109),Z6222,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3434,Z7204,(R (R Z190 u72 72) u84 84)⟩,⟨Z1186,Z4234,Z1186,Z1186⟩,⟨Z1857,Z5142,Z1857,Z1857⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z485,Z3675,Z7357,Z485⟩,⟨Z1355,Z4587,Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5697,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),Z6588,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z750,Z3861,Z7556,Z750⟩,⟨(R u93 Z1491 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2231,Z6040,Z2231,Z2231⟩,⟨(R u62 Z2952 62),Z6763,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3274,Z6883,(R u65 Z34 65)⟩,⟨Z1111,(R Z4107 u76 76),Z7770,Z1111⟩,⟨Z1737,(R Z4953 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2495 49),Z6272,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3527,Z7242,(R Z269 u8 8)⟩,⟨(R u20 Z1212 20),Z4346,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1927,Z5258,Z1927,Z1927⟩,⟨(R u20 Z2638 20),Z6476,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z522,Z3724,Z7491,Z522⟩,⟨Z1386,Z4694,Z1386,Z1386⟩,⟨Z2067,Z5801,Z2067,Z2067⟩,⟨Z2851,Z6654,Z2851,Z2851⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z3886,Z7622,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z4821 u8 8) u72 72),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2305 45),Z6082,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3023 u60 60),Z6797,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,Z6974,(R u65 Z68 65)⟩,⟨Z1136,Z4151,Z7811,Z1136⟩,⟨(R u103 Z1798 103),(R Z5002 u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3575,Z7267,Z314⟩,⟨(R u93 Z1281 93),Z4418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5464,Z1956,Z1956⟩,⟨Z2734,Z6510,Z2734,Z2734⟩⟩,⟨⟨(R Z562 u76 76),Z3774,Z7510,(R Z562 u76 76)⟩,⟨Z1411,(R (R (R Z4744 u8 8) u72 72) u76 76),Z1411,Z1411⟩,⟨(R Z2157 u44 44),Z5974,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2869,Z6688,Z2869,Z2869⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z3998 u8 8) u72 72),Z7657,(R Z930 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z6132,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3085 124),Z6815,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z7093,(R u65 Z116 65)⟩,⟨Z1158,Z4200,Z1158,Z1158⟩,⟨(R Z1839 u44 44),Z5058,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7321,(R u65 Z434 65)⟩,⟨Z1327,Z4516,Z1327,Z1327⟩,⟨(R u103 Z2006 103),Z5583,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2785 u126 126),Z6550,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3826,Z7528,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1452 124),(R (R Z4764 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨Z2885,Z6735,Z2885,Z2885⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4026 u8 8) u72 72),Z7688,(R u20 Z991 20)⟩,⟨(R u16 Z1623 16),(R (R Z4867 u8 8) u72 72),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2359 109),Z6184,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3246,Z6860,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4075 u76 76),Z7738,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6232,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3454,Z7209,Z194⟩,⟨Z1193,Z4250,Z1193,Z1193⟩,⟨(R u108 Z1861 108),Z5174,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2603 113),Z6448,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3691,Z7365,Z502⟩,⟨Z1359,Z4606,Z1359,Z1359⟩,⟨Z2044,Z5742,Z2044,Z2044⟩,⟨Z2835,Z6606,Z2835,Z2835⟩⟩,⟨⟨(R Z774 u80 80),Z3874,Z7567,(R Z774 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2270 108),Z6054,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2970 u60 60),Z6770,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3284,Z6918,(R u1 Z38 1)⟩,⟨Z1118,(R Z4119 u76 76),Z7775,Z1118⟩,⟨Z1760,(R Z4959 u76 76),Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z6280,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z282,Z3536,Z7247,Z282⟩,⟨Z1229,Z4356,Z1229,Z1229⟩,⟨Z1937,Z5264,Z1937,Z1937⟩,⟨(R u124 Z2659 124),Z6484,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z534,Z3738,Z7496,Z534⟩,⟨Z1392,Z4717,Z1392,Z1392⟩,⟨(R Z2082 u72 72),Z5849,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2855,Z6664,Z2855,Z2855⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z3976 u8 8) u72 72) u76 76),Z7633,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3030 124),Z6802,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z87,Z3321,Z7022,Z87⟩,⟨Z1141,Z4164,Z7846,Z1141⟩,⟨Z1815,(R Z5011 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2520 113),Z6380,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3589,Z7286,(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),Z4442,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5475,Z1963,Z1963⟩,⟨Z2750,Z6518,Z2750,Z2750⟩⟩,⟨⟨Z567,Z3799,Z7514,Z567⟩,⟨(R u20 Z1415 20),(R (R (R Z4750 u8 8) u72 72) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2162 u44 44),Z5982,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2873,Z6704,Z2873,Z2873⟩⟩,⟨⟨Z934,(R (R Z4006 u8 8) u72 72),Z7663,Z934⟩,⟨(R u93 Z1580 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),Z6146,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3089 124),Z6820,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3376,Z7112,(R u65 Z126 65)⟩,⟨Z1169,Z4207,Z1169,Z1169⟩,⟨Z1845,Z5063,Z1845,Z1845⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3642,Z7332,(R u65 Z447 65)⟩,⟨Z1333,Z4538,Z1333,Z1333⟩,⟨(R u103 Z2010 103),Z5601,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2792,Z6558,Z2792,Z2792⟩⟩,⟨⟨Z671,Z3842,Z7534,Z671⟩,⟨(R u29 Z1473 29),(R (R Z4771 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2211 u44 44),Z6014,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2889,Z6748,Z2889,Z2889⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4030 u8 8) u72 72),Z7695,(R u20 Z995 20)⟩,⟨Z1628,(R (R Z4872 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,⟨(R u62 Z3176 62),Z6840,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R Z3183 u61 61) 62),Z6846,(R u1 Z5 1)⟩,⟨(R u20 Z1000 20),(R (R Z4036 u8 8) u72 72),Z7704,(R u20 Z1000 20)⟩,⟨Z1645,(R (R Z4888 u8 8) u72 72),Z1645,Z1645⟩,⟨(R u45 Z2395 45),Z6202,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3388,Z7179,Z139⟩,⟨Z1175,Z4218,Z1175,Z1175⟩,⟨Z1850,Z5093,Z1850,Z1850⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨Z466,Z3651,Z7345,Z466⟩,⟨Z1345,Z4555,Z1345,Z1345⟩,⟨(R u103 Z2021 103),Z5621,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),Z6568,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z718 u80 80),Z3850,Z7542,(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z4777 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2219 108),Z6024,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2895 49),Z6755,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3263,Z6871,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4088 u76 76),Z7745,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2472 108),Z6250,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z7224,(R u65 Z232 65)⟩,⟨Z1201,Z4322,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5223,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),Z6458,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3712,Z7386,(R Z507 u76 76)⟩,⟨Z1375,Z4658,Z1375,Z1375⟩,⟨(R Z2056 u8 8),Z5757,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2844,Z6616,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z783 16),Z3879,Z7582,(R u16 Z783 16)⟩,⟨(R u29 Z1501 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6064,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2988 124),Z6776,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3299,Z6949,(R u1 Z45 1)⟩,⟨Z1124,Z4132,Z7796,Z1124⟩,⟨Z1774,(R Z4980 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6354,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3564,Z7255,(R Z294 u72 72)⟩,⟨(R Z1249 u84 84),Z4378,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1946,Z5284,Z1946,Z1946⟩,⟨(R Z2677 u84 84),Z6492,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z551,Z3760,Z7502,Z551⟩,⟨Z1402,(R (R (R Z4736 u8 8) u72 72) u76 76),Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5956,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2860,Z6673,Z2860,Z2860⟩⟩,⟨⟨Z883,(R (R Z3983 u8 8) u72 72),Z7641,Z883⟩,⟨Z1553,(R (R Z4833 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6807,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,Z7083,(R u1 Z92 1)⟩,⟨Z1146,Z4176,Z1146,Z1146⟩,⟨Z1824,(R Z5022 u76 76),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3596,Z7310,Z343⟩,⟨Z1310,Z4470,Z1310,Z1310⟩,⟨Z1971,Z5505,Z1971,Z1971⟩,⟨Z2772,Z6533,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z576 16),Z3816,Z7520,(R u16 Z576 16)⟩,⟨(R u20 Z1424 20),(R (R Z4756 u8 8) u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2173 108),Z5990,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2878,Z6721,Z2878,Z2878⟩⟩,⟨⟨Z980,(R (R Z4011 u8 8) u72 72),Z7676,Z980⟩,⟨(R u93 Z1591 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6156,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6828,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3229,Z6851,(R u1 Z12 1)⟩,⟨(R u20 Z1004 20),(R Z4051 u76 76),Z7722,(R u20 Z1004 20)⟩,⟨Z1654,(R (R Z4894 u8 8) u72 72),Z1654,Z1654⟩,⟨(R u109 Z2412 109),Z6214,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3427,Z7187,(R Z163 u8 8)⟩,⟨Z1181,Z4227,Z1181,Z1181⟩,⟨Z1854,Z5138,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z3671,Z7353,Z476⟩,⟨Z1350,Z4573,Z1350,Z1350⟩,⟨(R u103 Z2026 103),Z5658,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2820,Z6582,Z2820,Z2820⟩⟩,⟨⟨Z722,Z3855,Z7552,Z722⟩,⟨(R u93 Z1488 93),(R (R Z4783 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2224 108),Z6034,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2939 113),Z6760,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 Z3268 62),Z6876,(R u65 Z30 65)⟩,⟨Z1105,(R Z4100 u76 76),Z7757,Z1105⟩,⟨Z1734,(R Z4925 u76 76),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6260,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3501,Z7238,Z255⟩,⟨(R u20 Z1206 20),Z4334,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5249,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2626,Z6470,Z2626,Z2626⟩⟩,⟨⟨Z512,Z3718,Z7397,Z512⟩,⟨Z1383,Z4680,Z1383,Z1383⟩,⟨(R u103 Z2061 103),Z5779,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2848,Z6624,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z790 16),Z3883,Z7594,(R u16 Z790 16)⟩,⟨(R u29 Z1506 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),Z6072,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6794,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3309 124),Z6954,(R u65 Z65 65)⟩,⟨Z1133,Z4139,Z7807,Z1133⟩,⟨(R Z1791 u39 39),(R Z4991 u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3570,Z7263,Z298⟩,⟨(R (R Z1253 u72 72) u84 84),Z4398,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6500,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3767,Z7507,(R Z559 u76 76)⟩,⟨Z1408,(R (R (R Z4740 u8 8) u72 72) u76 76),Z1408,Z1408⟩,⟨Z2133,Z5964,Z2133,Z2133⟩,⟨Z2866,Z6680,Z2866,Z2866⟩⟩,⟨⟨Z927,(R (R Z3992 u8 8) u72 72),Z7651,Z927⟩,⟨(R u29 Z1557 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6812,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,Z7087,(R u1 Z103 1)⟩,⟨Z1152,Z4194,Z1152,Z1152⟩,⟨Z1831,(R Z5042 u76 76),Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6398,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3619,Z7315,(R Z347 u72 72)⟩,⟨Z1321,Z4494,Z1321,Z1321⟩,⟨Z1975,Z5550,Z1975,Z1975⟩,⟨(R Z2782 u126 126),Z6540,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z589 u44 44),Z3821,Z7525,(R Z589 u44 44)⟩,⟨Z1440,(R (R Z4761 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u108 Z2178 108),Z5996,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2882,Z6729,Z2882,Z2882⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4016 u8 8) u72 72),Z7684,(R Z986 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6178,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6833,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3237 u61 61),Z6857,(R u1 Z18 1)⟩,⟨(R u20 Z1008 20),(R Z4070 u76 76),Z7733,(R u20 Z1008 20)⟩,⟨(R Z1658 u80 80),(R Z4907 u76 76),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6224,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3437,Z7205,(R (R Z191 u76 76) u84 84)⟩,⟨Z1187,Z4238,Z1187,Z1187⟩,⟨(R u108 Z1858 108),Z5148,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3677,Z7361,Z491⟩,⟨Z1356,Z4588,Z1356,Z1356⟩,⟨Z2030,Z5713,Z2030,Z2030⟩,⟨(R u103 Z2827 103),Z6592,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z771 u80 80),Z3866,Z7559,(R Z771 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨(R u62 Z2953 62),Z6766,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z35,(R u62 Z3278 62),Z6887,Z35⟩,⟨Z1114,(R Z4108 u76 76),Z7771,Z1114⟩,⟨Z1749,(R Z4954 u76 76),Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z6274,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3528,Z7243,(R Z270 u8 8)⟩,⟨(R u20 Z1214 20),Z4348,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1928,Z5259,Z1928,Z1928⟩,⟨(R u20 Z2644 20),Z6478,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z525,Z3733,Z7492,Z525⟩,⟨Z1388,Z4696,Z1388,Z1388⟩,⟨Z2068,Z5806,Z2068,Z2068⟩,⟨Z2852,Z6656,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3958,Z7625,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z4822 u8 8) u72 72),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2306 45),Z6084,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3026 124),Z6798,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,Z7000,(R u65 Z69 65)⟩,⟨Z1137,Z4155,Z7833,Z1137⟩,⟨Z1801,(R Z5005 u76 76),Z1801,Z1801⟩,⟨(R u113 Z2517 113),Z6370,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3577,Z7278,(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),Z4420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5469,Z1957,Z1957⟩,⟨(R u62 Z2742 62),Z6512,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z563 u76 76),Z3793,Z7511,(R Z563 u76 76)⟩,⟨Z1412,(R (R (R Z4745 u8 8) u72 72) u76 76),Z1412,Z1412⟩,⟨(R Z2158 u44 44),Z5976,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2870,Z6692,Z2870,Z2870⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z3999 u8 8) u72 72),Z7659,(R Z931 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z6134,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6817,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,Z7094,(R u65 Z117 65)⟩,⟨Z1160,Z4202,Z1160,Z1160⟩,⟨(R Z1840 u44 44),Z5059,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,Z7322,(R u65 Z440 65)⟩,⟨Z1328,Z4531,Z1328,Z1328⟩,⟨(R u103 Z2007 103),Z5587,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2786 u126 126),Z6552,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3827,Z7530,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4767 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z2886,Z6736,Z2886,Z2886⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4027 u8 8) u72 72),Z7689,(R u20 Z992 20)⟩,⟨Z1624,(R (R Z4869 u8 8) u72 72),Z1624,Z1624⟩,⟨(R u109 Z2360 109),Z6186,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6837,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3258,Z6861,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4078 u76 76),Z7739,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4911 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2455 16),Z6238,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,Z7212,(R u1 Z195 1)⟩,⟨Z1195,Z4251,Z1195,Z1195⟩,⟨(R u108 Z1862 108),Z5177,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2604 113),Z6450,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z3694,Z7369,Z503⟩,⟨Z1360,Z4607,Z1360,Z1360⟩,⟨Z2047,Z5743,Z2047,Z2047⟩,⟨Z2840,Z6608,Z2840,Z2840⟩⟩,⟨⟨Z776,Z3875,Z7572,Z776⟩,⟨(R u93 Z1496 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6056,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z2975 124),Z6771,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3295 124),Z6922,(R u1 Z39 1)⟩,⟨Z1119,(R Z4120 u76 76),Z7782,Z1119⟩,⟨Z1761,(R Z4966 u76 76),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6284,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3538,Z7248,Z290⟩,⟨Z1231,Z4366,Z1231,Z1231⟩,⟨Z1940,Z5267,Z1940,Z1940⟩,⟨Z2660,Z6486,Z2660,Z2660⟩⟩,⟨⟨Z536,Z3739,Z7497,Z536⟩,⟨Z1394,Z4718,Z1394,Z1394⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z2856,Z6666,Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3978 u8 8) u72 72),Z7634,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6098,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3031 124),Z6803,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z7029,Z88⟩,⟨Z1142,Z4167,Z7847,Z1142⟩,⟨Z1818,(R Z5014 u76 76),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3591,Z7289,(R Z326 u39 39)⟩,⟨(R u93 Z1299 93),Z4444,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z5476,Z1966,Z1966⟩,⟨(R u62 Z2754 62),Z6520,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z568,Z3810,Z7516,Z568⟩,⟨Z1416,(R (R Z4751 u8 8) u72 72),Z1416,Z1416⟩,⟨(R u108 Z2164 108),Z5984,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2874,Z6706,Z2874,Z2874⟩⟩,⟨⟨Z936,(R (R Z4007 u8 8) u72 72),Z7666,Z936⟩,⟨(R u93 Z1581 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),Z6148,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6823,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,Z7117,(R u65 Z127 65)⟩,⟨Z1170,Z4210,Z1170,Z1170⟩,⟨(R u108 Z1846 108),Z5064,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3644,Z7341,Z455⟩,⟨Z1335,Z4550,Z1335,Z1335⟩,⟨(R u103 Z2011 103),Z5603,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2796,Z6560,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z682 16),Z3843,Z7537,(R u16 Z682 16)⟩,⟨(R u29 Z1474 29),(R (R Z4772 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2212 u44 44),Z6016,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2890,Z6750,Z2890,Z2890⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4031 u8 8) u72 72),Z7696,(R u20 Z996 20)⟩,⟨Z1637,(R (R Z4875 u8 8) u72 72),Z1637,Z1637⟩,⟨(R u45 Z2383 45),Z6194,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6842,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,Z6847,(R u1 Z6 1)⟩,⟨(R u20 Z1001 20),(R (R Z4046 u8 8) u72 72),Z7706,(R u20 Z1001 20)⟩,⟨Z1647,(R (R Z4889 u8 8) u72 72),Z1647,Z1647⟩,⟨(R u45 Z2398 45),Z6204,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z141,Z3390,Z7180,Z141⟩,⟨Z1178,Z4219,Z1178,Z1178⟩,⟨Z1851,Z5098,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,Z3653,Z7349,Z471⟩,⟨Z1347,Z4556,Z1347,Z1347⟩,⟨(R u103 Z2022 103),Z5624,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,Z6572,Z2817,Z2817⟩⟩,⟨⟨(R Z719 u80 80),Z3852,Z7543,(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z4778 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2220 108),Z6026,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2927 113),Z6756,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3264,Z6872,(R u65 Z27 65)⟩,⟨Z1091,(R Z4094 u76 76),Z7746,Z1091⟩,⟨Z1712,(R Z4922 u76 76),Z1712,Z1712⟩,⟨(R u108 Z2473 108),Z6252,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3472,Z7227,(R u65 Z233 65)⟩,⟨(R u20 Z1202 20),Z4328,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1905 109),Z5236,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z6460,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3713,Z7387,(R Z508 u76 76)⟩,⟨Z1380,Z4675,Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5760,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2845,Z6618,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z784 16),Z3880,Z7583,(R u16 Z784 16)⟩,⟨(R u29 Z1502 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6066,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z2997 u126 126),Z6777,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,Z6950,(R u65 Z62 65)⟩,⟨Z1125,Z4134,Z7803,Z1125⟩,⟨(R Z1787 u39 39),(R Z4981 u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),Z6356,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3566,Z7257,(R Z295 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4380,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1947,Z5298,Z1947,Z1947⟩,⟨Z2681,Z6494,Z2681,Z2681⟩⟩,⟨⟨Z555,Z3762,Z7503,Z555⟩,⟨Z1403,(R (R (R Z4737 u8 8) u72 72) u76 76),Z1403,Z1403⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2862,Z6674,Z2862,Z2862⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z3984 u8 8) u72 72),Z7642,(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,Z6808,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,Z7084,(R u1 Z99 1)⟩,⟨Z1147,Z4186,Z1147,Z1147⟩,⟨Z1825,(R Z5028 u76 76),Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3613,Z7311,(R u103 Z344 103)⟩,⟨Z1311,Z4471,Z1311,Z1311⟩,⟨Z1972,Z5526,Z1972,Z1972⟩,⟨Z2773,Z6534,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z577 16),Z3817,Z7521,(R u16 Z577 16)⟩,⟨Z1425,(R (R Z4757 u8 8) u72 72),Z1425,Z1425⟩,⟨(R u108 Z2175 108),Z5992,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2879,Z6723,Z2879,Z2879⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4012 u8 8) u72 72),Z7677,(R Z983 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),Z6160,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6829,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3233 u61 61),Z6853,(R u1 Z13 1)⟩,⟨(R u20 Z1005 20),(R Z4055 u76 76),Z7725,(R u20 Z1005 20)⟩,⟨(R Z1655 u80 80),(R (R Z4897 u8 8) u72 72),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6216,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3430,Z7202,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1183,Z4228,Z1183,Z1183⟩,⟨(R u108 Z1855 108),Z5139,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,Z3672,Z7354,Z478⟩,⟨Z1353,Z4575,Z1353,Z1353⟩,⟨(R u103 Z2027 103),Z5666,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2821 103),Z6584,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z724,Z3856,Z7553,Z724⟩,⟨(R u93 Z1489 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2225 108),Z6036,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2942,Z6761,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3272,Z6877,(R u65 Z31 65)⟩,⟨Z1107,(R Z4102 u76 76),Z7758,Z1107⟩,⟨Z1735,(R Z4927 u76 76),Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6264,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3505,Z7239,Z267⟩,⟨(R u20 Z1208 20),Z4336,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1924,Z5254,Z1924,Z1924⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨Z518,Z3719,Z7489,Z518⟩,⟨Z1384,Z4691,Z1384,Z1384⟩,⟨(R u103 Z2062 103),Z5782,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2849,Z6626,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z793 16),Z3884,Z7596,(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z4819 u8 8) u72 72),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2301 45),Z6078,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3020 u60 60),Z6795,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3310,Z6958,(R u65 Z66 65)⟩,⟨Z1134,Z4143,Z7808,Z1134⟩,⟨(R u103 Z1796 103),(R Z4992 u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),Z6364,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3572,Z7264,(R Z299 u72 72)⟩,⟨Z1254,Z4402,Z1254,Z1254⟩,⟨Z1953,Z5439,Z1953,Z1953⟩,⟨(R u113 Z2720 113),Z6502,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3769,Z7508,(R Z560 u76 76)⟩,⟨Z1409,(R (R (R Z4741 u8 8) u72 72) u76 76),Z1409,Z1409⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨Z2867,Z6682,Z2867,Z2867⟩⟩,⟨⟨Z928,(R (R Z3994 u8 8) u72 72),Z7654,Z928⟩,⟨(R u29 Z1564 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6128,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),Z6813,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,Z7089,(R u1 Z104 1)⟩,⟨Z1154,Z4196,Z1154,Z1154⟩,⟨Z1834,(R Z5046 u76 76),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6400,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z406,Z3620,Z7319,Z406⟩,⟨Z1322,Z4498,Z1322,Z1322⟩,⟨Z1976,Z5555,Z1976,Z1976⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3823,Z7526,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1443 124),(R (R Z4762 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2180,Z5998,Z2180,Z2180⟩,⟨Z2883,Z6731,Z2883,Z2883⟩⟩,⟨⟨Z988,(R (R Z4022 u8 8) u72 72),Z7686,Z988⟩,⟨Z1604,(R (R Z4863 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2356 109),Z6180,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3100 124),Z6834,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3242,Z6858,(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),(R Z4071 u76 76),Z7735,(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6226,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3451,Z7206,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1190,Z4239,Z1190,Z1190⟩,⟨(R u108 Z1859 108),Z5158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2591 49),Z6445,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3689,Z7362,Z492⟩,⟨Z1357,Z4593,Z1357,Z1357⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R u103 Z2830 103),Z6596,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z772 u80 80),Z3868,Z7560,(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u62 Z2964 62),Z6768,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 Z3279 62),Z6903,(R u1 Z36 1)⟩,⟨Z1116,(R Z4117 u76 76),Z7773,Z1116⟩,⟨Z1756,(R Z4956 u76 76),Z1756,Z1756⟩,⟨(R u49 Z2498 49),Z6276,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3530,Z7245,(R Z273 u8 8)⟩,⟨Z1216,Z4350,Z1216,Z1216⟩,⟨Z1930,Z5261,Z1930,Z1930⟩,⟨(R u20 Z2647 20),Z6480,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z531,Z3735,Z7493,Z531⟩,⟨Z1389,Z4706,Z1389,Z1389⟩,⟨Z2070,Z5807,Z2070,Z2070⟩,⟨Z2853,Z6658,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z3974 u8 8) u72 72) u76 76),Z7629,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2308 45),Z6086,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3028 124),Z6800,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z7001,(R u65 Z70 65)⟩,⟨Z1138,Z4156,Z7835,Z1138⟩,⟨(R u103 Z1808 103),(R Z5007 u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),Z6372,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3578,Z7281,(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z4422,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5472,Z1961,Z1961⟩,⟨(R u62 Z2748 62),Z6514,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z564,Z3794,Z7512,Z564⟩,⟨Z1413,(R (R (R Z4746 u8 8) u72 72) u76 76),Z1413,Z1413⟩,⟨(R Z2159 u44 44),Z5978,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2871,Z6696,Z2871,Z2871⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4002 u8 8) u72 72),Z7661,(R Z932 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2328 109),Z6136,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3087 124),Z6818,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,Z7106,(R u65 Z118 65)⟩,⟨Z1164,Z4203,Z1164,Z1164⟩,⟨(R Z1842 u44 44),Z5061,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3639,Z7324,(R u65 Z441 65)⟩,⟨Z1329,Z4534,Z1329,Z1329⟩,⟨(R u103 Z2008 103),Z5589,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2787,Z6554,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3829,Z7531,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4769 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,Z6010,Z2209,Z2209⟩,⟨Z2887,Z6742,Z2887,Z2887⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4028 u8 8) u72 72),Z7691,(R u20 Z993 20)⟩,⟨(R u16 Z1625 16),(R (R Z4870 u8 8) u72 72),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2362 109),Z6188,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u62 Z3169 62),Z6838,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3259,Z6862,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4082 u76 76),Z7740,(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4914 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u44 44),Z6240,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z7214,(R u65 Z221 65)⟩,⟨Z1196,Z4314,Z1196,Z1196⟩,⟨Z1863,Z5211,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6452,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3707,Z7371,Z504⟩,⟨Z1368,Z4608,Z1368,Z1368⟩,⟨(R (R Z2052 u8 8) u39 39),Z5746,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2841,Z6610,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z778 16),Z3876,Z7575,(R u16 Z778 16)⟩,⟨(R u93 Z1497 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6058,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z2976 124),Z6773,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3296 124),Z6946,(R u1 Z40 1)⟩,⟨Z1120,Z4123,Z7785,Z1120⟩,⟨Z1762,(R Z4967 u76 76),Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z6292,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3539,Z7249,Z291⟩,⟨Z1236,Z4368,Z1236,Z1236⟩,⟨Z1941,Z5273,Z1941,Z1941⟩,⟨(R u124 Z2662 124),Z6488,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z537,Z3756,Z7498,Z537⟩,⟨Z1395,Z4720,Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z5922,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2857,Z6668,Z2857,Z2857⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3979 u8 8) u72 72),Z7637,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z6100,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3032 124),Z6804,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z7030,(R u1 Z89 1)⟩,⟨Z1143,Z4170,Z1143,Z1143⟩,⟨Z1819,(R Z5015 u76 76),Z1819,Z1819⟩,⟨Z2522,Z6384,Z2522,Z2522⟩⟩,⟨⟨Z340,Z3593,Z7307,Z340⟩,⟨Z1304,Z4450,Z1304,Z1304⟩,⟨Z1967,Z5477,Z1967,Z1967⟩,⟨Z2757,Z6524,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z570 16),Z3811,Z7517,(R u16 Z570 16)⟩,⟨(R u20 Z1418 20),(R (R Z4753 u8 8) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2165 108),Z5986,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2875,Z6708,Z2875,Z2875⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4008 u8 8) u72 72),Z7673,(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6150,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3091 124),Z6824,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,Z7165,(R u65 Z128 65)⟩,⟨Z1171,Z4211,Z1171,Z1171⟩,⟨Z1847,Z5067,Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3645,Z7342,Z459⟩,⟨Z1336,Z4552,Z1336,Z1336⟩,⟨(R u103 Z2013 103),Z5608,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2809,Z6562,Z2809,Z2809⟩⟩,⟨⟨Z696,Z3845,Z7538,Z696⟩,⟨(R u29 Z1475 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2213 u44 44),Z6018,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2891,Z6752,Z2891,Z2891⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4032 u8 8) u72 72),Z7697,(R u20 Z997 20)⟩,⟨Z1639,(R (R Z4883 u8 8) u72 72),Z1639,Z1639⟩,⟨(R u45 Z2385 45),Z6196,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6843,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38516 ok38516)
