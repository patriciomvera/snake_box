import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s23323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 35736342749209) (lf 8265105202209998159902) (lf 35736342749209) (lf 35736342749209)) (node (lf 15637995717) (lf 1130512368053829652) (lf 15637995717) (lf 15637995717)) (node (lf 16040927463) (lf 7674584203072756809742) (lf 16040927463) (lf 16040927463))) (node (node (lf 80396297311661228071944203) (lf 918841539252813888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926672416781) (lf 95665967972398) (lf 59926672416781) (lf 59926672416781)) (node (lf 7584096337) (lf 1071947981182058534) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 9076734915458884042774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090458612383752) (lf 7084360455804573614104) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 31339772698647) (lf 8265060184905422045248) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 1130537662458789992) (lf 5973401625) (lf 5973401625)) (node (lf 1040449) (lf 9076861025044543668262) (lf 1040449) (lf 1040449))) (node (node (lf 48929945346057) (lf 819740902410338332) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 675616913140924428) (lf 8523603999) (lf 8523603999)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 107212585287704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7896017206044386557996) (lf 1400995) (lf 1400995)) (node (lf 15638077577) (lf 1062934734277804054) (lf 15638077577) (lf 15638077577)) (node (lf 1974505) (lf 8781587005880947834894) (lf 1974505) (lf 1974505))) (node (node (lf 95118293049477) (lf 116559172304980) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 864790092823658548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972254741) (lf 130852286480432) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416484532) (lf 108856349163552) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117108257235091) (lf 864774699660869656) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 1008911878103760960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 9076428662987640897544) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 1107999865461932080) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507029) (lf 963856090620674076) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 1098963530357309448) (lf 4228309039) (lf 4228309039)) (node (lf 123709958062288) (lf 9002749775282748817420) (lf 123709958062288) (lf 123709958062288)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1008900880974069804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 127553751547936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1098959680723746836) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863536651) (lf 7526974227183351070744) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703085) (lf 963869284760207412) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 1130512371275055172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913369) (lf 1107994367903711264) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 963853891463200792) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 112158642765900) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 675614714117668872) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 8781713137456840015942) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 783713204902936606) (lf 1269899) (lf 1269899)) (node (lf 96716463925156082222497824) (lf 972862741059141644) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 8707800028486463782924) (lf 1990819) (lf 1990819)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 107214061682734) (lf 10134560903) (lf 10134560903)) (node (lf 127555698213028) (lf 7896026214343152943150) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806791) (lf 1071946881670430756) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 882787994900365334) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435940873) (lf 6715389545532692463640) (lf 5435940873) (lf 5435940873)) (node (lf 93091568025198314593337380) (lf 954863182198456374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1130537660177088582) (lf 135804250415255) (lf 135804250415255)) (node (lf 729145) (lf 7674674287159932289060) (lf 729145) (lf 729145))) (node (node (lf 100615985488007) (lf 7527046286976412385308) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1080981566635507798) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1098953083654111240) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 9076897092324469669996) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 864777998195752990) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 936833944174329870) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443613413) (lf 9002686725987477143566) (lf 16443613413) (lf 16443613413)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 878288798956634136) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 1008893186271871006) (lf 2214830105) (lf 2214830105)) (node (lf 14027382921) (lf 1062934734143586324) (lf 14027382921) (lf 14027382921)) (node (lf 16577847527) (lf 972855590743572494) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 1008911880586788928) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 963865986091106350) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 101165472088112) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 9076843001849941131286) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013707411) (lf 810731504266543128) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 963875879145553984) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 1130537662727225452) (lf 6510288921) (lf 6510288921)) (node (lf 1024097) (lf 1098979471933243440) (lf 1024097) (lf 1024097))) (node (node (lf 31337759285257) (lf 864776898684125212) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 828747552714588168) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 747674506507845644) (lf 1843297) (lf 1843297)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 810737553593761820) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 810742499382820908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874094915720) (lf 1130538756467507222) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 9002983963562884136974) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 123158389555296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 8855355988668131672116) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 138005219033136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800663) (lf 129749620228128) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339658901) (lf 8855355973274968883224) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 954875276826361932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 639585917098639368) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1062977062656868400) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 1080949680798302236) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341871) (lf 698136016963354636) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 891789696731316236) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 89620801880094) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 963864886713696300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 135247849324571) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 936830091722620948) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 702645113075236888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 1080962875072053300) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1062957274601717828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974905) (lf 1107999865461932064) (lf 974905) (lf 974905))) (node (node (lf 47832447000599) (lf 1008889887871205400) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 117656066375758) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 74770012176392) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9076770976141740277840) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 810734802667208734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953567420) (lf 698139315632504846) (lf 12953567420) (lf 12953567420)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 954862087988478004) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 864786791201767470) (lf 1400875) (lf 1400875)) (node (lf 61029271330887) (lf 1130504672680280102) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856913489) (lf 1044917583901622294) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214699017) (lf 8855211858086892765208) (lf 2214699017) (lf 2214699017)) (node (lf 134702591025317) (lf 100064014483510) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 1044949473161969744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 8560226089090658467876) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551489900690) (lf 8264925057125391384604) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 1080987064327864416) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9076770936559321677832) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 86441664369572614550798358) (lf 8265060166213724373022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15369609413) (lf 1062934733740933134) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 78068547059726) (lf 16443547813) (lf 16443547813)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 86869875327006) (lf 6509830173) (lf 6509830173)) (node (lf 14564335813) (lf 85222217875478) (lf 14564335813) (lf 14564335813)) (node (lf 16577781927) (lf 1107963581577953294) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 105564056043584) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 1080959576402952238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 108862053597232) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 936838887815544864) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 8855256894083166552088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 105561572622400) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 1108019657007087732) (lf 123709622509721) (lf 123709622509721)) (node (lf 925793) (lf 936857579513495600) (lf 925793) (lf 925793))) (node (node (lf 48932092911641) (lf 8855355975473992138780) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (node (lf 6510223393) (lf 936825693675978764) (lf 6510223393) (lf 6510223393)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 954852741669879836) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 7822284272944942678060) (lf 12148056197) (lf 12148056197)) (node (lf 5302214667) (lf 8254783520) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 675621310113693716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 131954482577520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 963869282075787316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007239381) (lf 1130517868027969592) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259798) (lf 972878680487821344) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108525670533) (lf 1008889885857792024) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 8855392030659290234956) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 9002650693891923230728) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 1108019656671526960) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850651272) (lf 8264916051025648255006) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 738675560435449868) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1062926485121531916) (lf 1925351) (lf 1925351)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 1080958477025542188) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323533) (lf 90170355744804) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 9002893894868871446548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95668115988614) (lf 7084261376612771282968) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 8265006136212335362102) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 936857584546742342) (lf 48934106488855) (lf 48934106488855)) (node (lf 958569) (lf 1099008059235991584) (lf 958569) (lf 958569))) (node (node (lf 87421443301523) (lf 6346391615862070296604) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 131949851967566) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 1098953083653980168) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 9076897076931306881104) (lf 3473695) (lf 3473695))) (node (node (lf 121506572181645) (lf 7896026205547059920926) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 738675560569667598) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9076897039547911536652) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 98966986276916) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 864786794288775214) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 9002758787979561713686) (lf 7584194641) (lf 7584194641))) (node (node (lf 5436088333) (lf 7084333434206809341976) (lf 5436088333) (lf 5436088333)) (node (lf 6936804533563976614036) (lf 8855401025763917086774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1130538760359821392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 9076861023945032040484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1253401) (lf 7527082315773431414812) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 10402881584) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 639588116121894924) (lf 6510338127) (lf 6510338127)) (lf 3408175)) (node (node (lf 122606218043535) (lf 954849988058923038) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736546106338197510) (lf 1130485979774369812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 936826793187606542) (lf 7986815079) (lf 7986815079)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 1008895936929988632) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 8855220876281263800364) (lf 303139) (lf 303139)) (node (lf 14564237449) (lf 1130512368188047382) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 7674737325460087685134) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217805837) (lf 112163273293900) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 819754096549871668) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 138003205521456) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 91262686642208) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 7822284261949826400280) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 963875881695756352) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368537) (lf 630578717843881992) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 1044949469739221040) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 8855392004271011168284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1098955282677235724) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 107212853706780) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 864785694911365164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 138001997414432) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 828743699054985236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301854223) (lf 5829873772398985314328) (lf 5301854223) (lf 5301854223)) (node (lf 62125695688749) (lf 8265096207105371308084) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 1130534360702631992) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 1107993268392067104) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7822230220957885309074) (lf 8265096191712208519192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 963882478899740748) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 7674512142180183867400) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 9076861034940148318264) (lf 3408153) (lf 3408153))) (node (node (lf 221203) (lf 7822203200455068467230) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 1130504670935449612) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8707745985290935238668) (lf 1990891) (lf 1990891)) (lf 3375445))) (node (node (node (lf 2617434119) (lf 1008901984982138926) (lf 2617434119) (lf 2617434119)) (node (lf 15637880997) (lf 810743598760230958) (lf 15637880997) (lf 15637880997)) (node (lf 130306960629901) (lf 936838887815544859) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080995317913796782) (lf 9076861015148939018260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288457229) (lf 8855148807692109463576) (lf 3288457229) (lf 3288457229)) (node (lf 31339638464533) (lf 7896125297933001785398) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1130531063107223622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 7674593222366639472676) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171548823) (lf 8264852999531353325596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 1080980467258097748) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 828737101985349640) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 9076861052532334362712) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 819742002056183838) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 828747553117241358) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 675618011578810382) (lf 6778560549) (lf 6778560549)) (lf 3514795))) (node (node (node (lf 1122439) (lf 1080971125167358006) (lf 1122439) (lf 1122439)) (node (lf 59926672416811) (lf 963865983540903982) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223439) (lf 1044926383417786406) (lf 6510223439) (lf 6510223439)) (node (lf 7583965233) (lf 1098960780235505686) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219401) (lf 8264925054926368129048) (lf 5436219401) (lf 5436219401)) (node (lf 9002857884217955877012) (lf 1008906380545622070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 1130538760896692312) (lf 5973401685) (lf 5973401685)) (node (lf 8523849825) (lf 7969822193439333613606) (lf 8523849825) (lf 8523849825))) (node (node (lf 48929945346069) (lf 810733703289798684) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 698139315229851656) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 666609713886167052) (lf 8523604055) (lf 8523604055)) (lf 3244337)) (node (node (lf 999903581552459918) (lf 86869740732446) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 85222083657748) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 1071934784021987342) (lf 7449927719) (lf 7449927719)) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 963857189998084126) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277897) (lf 936833944576983060) (lf 13356277897) (lf 13356277897)) (node (lf 16577798375) (lf 747675606690611214) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 954868685058244672) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 8855392014166615818286) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 1130534359494672422) (lf 15101206733) (lf 15101206733)) (node (lf 132507124990184) (lf 8560262110191096102934) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 7822230218754297856024) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 918839885421969472) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1130538761970434152) (lf 6510288981) (lf 6510288981)) (node (lf 8523751521) (lf 936849882931986480) (lf 8523751521) (lf 8523751521))) (node (node (lf 18143619751945) (lf 819740902544556060) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 7674521151578461880332) (lf 15101321431) (lf 15101321431)) (lf 3408183))) (node (node (node (lf 1089541) (lf 878288799225069596) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 8264952087519248678956) (lf 1466531) (lf 1466531)) (node (lf 15638143113) (lf 1130533258909286422) (lf 15638143113) (lf 15638143113)) (node (lf 16040960235) (lf 9002947934765865107470) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 117658683932758) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 864790092957876276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 134150821412912) (lf 64327403610133) (lf 64327403610133)) (node (lf 1103514964915290292) (lf 114354578391072) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626131) (lf 864774699795087384) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1080969472007602240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 5460875831733246869512) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 1044953867785797680) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 8855446047466539712540) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 1130537656016338952) (lf 4228309023) (lf 4228309023)) (node (lf 123709823844560) (lf 7674593209172499939340) (lf 123709823844560) (lf 123709823844560)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 810737553727979550) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 8855392013067104190508) (lf 12282355879) (lf 12282355879)) (node (lf 100344237589254090412032012) (lf 138004279394336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218401956012) (lf 1107966880112705556) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 43433863667727) (lf 702645109988229144) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583834161) (lf 1008905280899776564) (lf 7583834161) (lf 7583834161)) (node (lf 8117540287063797563540) (lf 936856485035114564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913337) (lf 1044949469739221024) (lf 7986913337) (lf 7986913337))) (node (node (lf 17044108140551) (lf 963853891597418520) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288719513) (lf 116556554731598) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 7674521149379438624776) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 9076861042636729712710) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 783713205037154334) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 1130531059214909452) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 8781587004781436207116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 819754099167117364) (lf 11208302727) (lf 11208302727)) (node (lf 127554490237064) (lf 8264961095818015064110) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535523106831) (lf 1098968479434702884) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 891795194289324054) (lf 1974385) (lf 1974385))) (node (node (lf 3288604687) (lf 7527046284777389129752) (lf 3288604687) (lf 3288604687)) (node (lf 93091568025198314593337364) (lf 963870381587415094) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 1130538759688732742) (lf 135804116164759) (lf 135804116164759)) (node (lf 7047159865) (lf 7674728330355460833316) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782210711) (lf 8855211860285916020764) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 1080981566769725526) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 18144022421519) (lf 864777998329970718) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953940561512599404548) (lf 972862741193359374) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 9076473702282449567758) (lf 15906676933) (lf 15906676933)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 774708756306296856) (lf 1335429) (lf 1335429)) (node (lf 35736342732825) (lf 1008893186406088734) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638143175) (lf 1130538756333289492) (lf 15638143175) (lf 15638143175)) (node (lf 16040911047) (lf 1044913185855242254) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 1080971125838446656) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 963865986225324078) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131956429430988) (lf 138001057775664) (lf 131956429430988) (lf 131956429430988)) (node (lf 132506990739664) (lf 9076861016248450646038) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14161191059) (lf 7084369463003828371480) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1008911876090347584) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 1108015261108060268) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024065) (lf 1107986671322202160) (lf 1024065) (lf 1024065))) (node (node (lf 48929945329673) (lf 864776898818342940) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107741) (lf 1130504670667014152) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 76969035431948) (lf 6510321745) (lf 6510321745)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 7896026213243641315372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874766020744) (lf 90170355646496) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 68727060930637) (lf 8781713106670514438158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095354028164) (lf 123156242088032) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 855780147877691534) (lf 918833288352202804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 1130511270958104632) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523800631) (lf 130849266073632) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525703317) (lf 918817895189413912) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 1008918473160114252) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 6789041405042750504968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 1108013059601662000) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 1080949680932519964) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341855) (lf 698139315498287116) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 936825693676109836) (lf 1990885) (lf 1990885)) (lf 3457357))) (node (node (node (lf 1105927) (lf 89620801896478) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1008900882853265452) (lf 12416508069) (lf 12416508069)) (node (lf 121510062301381) (lf 135250333057056) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574799) (lf 1062930883168043028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86871016292486) (lf 702645113209454616) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 98964503232564) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1130533261996294212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815065) (lf 1098997064119549984) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832446984211) (lf 1080947481775046680) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622745) (lf 117656200593486) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 828737101985218568) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 9076843033735778336848) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 810734802801426462) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953567416) (lf 698140415144149006) (lf 12953567416) (lf 12953567416)) (node (lf 7047258181) (lf 8781713105571002810380) (lf 7047258181) (lf 7047258181)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 1008905283517022260) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7822284274044454305838) (lf 3154485291) (lf 3154485291)) (node (lf 61028197523471) (lf 882796796832153638) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 1107967979624333334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288440841) (lf 774702707113295896) (lf 3288440841) (lf 3288440841)) (node (lf 134702591025301) (lf 8855392018564662329398) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 1130531063778312272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 8781587017975575740452) (lf 2056427) (lf 2056427))) (node (node (lf 7896026202252887867526) (lf 783712105525526556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 123153759043680) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 9076861008551869251592) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 86441664369572614550798350) (lf 8855355976573503766558) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369674949) (lf 1071941932995690510) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 828740400520101902) (lf 15369543845) (lf 15369543845)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 864780748853870616) (lf 1335431) (lf 1335431)) (node (lf 4362346521) (lf 7084333445201925619756) (lf 4362346521) (lf 4362346521)) (node (lf 15638077637) (lf 137998776008726) (lf 15638077637) (lf 15638077637)) (node (lf 15503777959) (lf 7674674275065304383502) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 107215269642304) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 1080959576537169966) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 138001997414448) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1062939679260966944) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 819738703387082776) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8265096213702441074752) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 1130538762775740532) (lf 14564384921) (lf 14564384921)) (node (lf 925761) (lf 972886377069330480) (lf 925761) (lf 925761))) (node (node (lf 48932092846089) (lf 918820094212669468) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 936833943771676680) (lf 12685058221) (lf 12685058221)) (node (lf 106389051217826615441096736) (lf 972854491231813644) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 963877533110681628) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 8265006130714777223212) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 138001057775648) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 7969669061156398088212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453707908) (lf 131954482593904) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1071961176664227982) (lf 1008905279020580916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 1130522266074546232) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 1062950674377408544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136348821) (lf 1080947480969461784) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655833) (lf 954875279510765644) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 5534689829625983565832) (lf 2056413) (lf 2056413)) (node (lf 3522835) (lf 7969930289725995352120) (lf 3522835) (lf 3522835))) (node (node (lf 1269787) (lf 8855211861385427648542) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1130494775330652172) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1098955282677366796) (lf 1990887) (lf 1990887)) (lf 3408207))) (node (node (node (lf 4764803079) (lf 94568939749420) (lf 4764803079) (lf 4764803079)) (node (lf 15637880999) (lf 94566456721452) (lf 15637880999) (lf 15637880999)) (node (lf 130306960629957) (lf 828752501791981604) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 9002947938064399990804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 7526983234382605828120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 8855301946572114755638) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130517868967493702) (lf 65426915254295) (lf 65426915254295)) (node (lf 958553) (lf 1108015258624950304) (lf 958553) (lf 958553))) (node (node (lf 118207768879251) (lf 7084261378811794538524) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 8456732750) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1107960283042938888) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8781695132953935151192) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730837) (lf 8264961087021922041886) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 747682759824424974) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 666610812324053006) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 1122313) (lf 864791194952532022) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 864786794422992942) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 936839992360697894) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 891795194289455126) (lf 7584194609) (lf 7584194609))) (node (node (lf 5436219405) (lf 7527055291976643887128) (lf 5436219405) (lf 5436219405)) (node (lf 9002857885867424759972) (lf 963870384137617462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1130531064315183192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 936839987327270950) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18143619768341) (lf 7822230220953321111580) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056363) (lf 129752774959212) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 6789041407241773760524) (lf 8523620447) (lf 8523620447)) (lf 3457327)) (node (node (lf 855771350710796430) (lf 963857187447881758) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504384708614) (lf 85222083526676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 972855590743441422) (lf 7047274567) (lf 7047274567)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 89620399226904) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 783720901618548780) (lf 319523) (lf 319523)) (node (lf 15637979273) (lf 1130517865746268182) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 7969930266636251168782) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 131954482479182) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 819754096684089396) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 127553751547952) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 936839987327189024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 7896071238244798824472) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 963875881829974080) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 6789032397843495747592) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 1062963868517138480) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107194376) (lf 954848891231698972) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362592303) (lf 1062934733338279944) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 1107962482066194444) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 89620667678748) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 7822338316140471222316) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928820162629) (lf 114359611818016) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 936830091722489876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5301985295) (lf 6346382606463792283672) (lf 5301985295) (lf 5301985295)) (node (lf 4362477615) (lf 954862085371232308) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 1130537659237564472) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 936857579513495584) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822230218758660702340) (lf 954846692208443416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 1008918475173527628) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 7969660047360073564168) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 9076897063737167347768) (lf 3424537) (lf 3424537))) (node (node (lf 1286299) (lf 7895990176750040891422) (lf 1286299) (lf 1286299)) (node (lf 35737953509409) (lf 882790748511567884) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925315) (lf 7674737324360576057356) (lf 1925315) (lf 1925315)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 1080971124630487086) (lf 4764917767) (lf 4764917767)) (node (lf 15637717129) (lf 810743598894448686) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132676) (lf 936838890701586468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 9076897043945958047764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435940877) (lf 711652312329994264) (lf 5435940877) (lf 5435940877)) (node (lf 64325255864357) (lf 8265060179407863906358) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511405016791359471638) (lf 1062958374113345606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852466233) (lf 936838887815643172) (lf 7852466233) (lf 7852466233))) (node (node (lf 118207768879239) (lf 8855148809891132719132) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 116556689277012) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 936823494652854280) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 9076897081329353392216) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 864777995108745246) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1130504671069667342) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 675618012652552206) (lf 15906709733) (lf 15906709733)) (lf 3178857))) (node (node (node (lf 1122437) (lf 100066497888310) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 1008901980485697582) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965263) (lf 1130531060959739942) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 1107967979624464406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5436219425) (lf 8855220865286147522584) (lf 5436219425) (lf 5436219425)) (node (lf 9002857885867424645268) (lf 1080963974449463350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 1062977065811017832) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523849793) (lf 9076626837863919976486) (lf 8523849793) (lf 8523849793))) (node (node (lf 18143619768329) (lf 819740899323330588) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575925) (lf 698140414741495816) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 7674512144379207122956) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 18144022470681) (lf 86869874950174) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035945575395639430) (lf 137998641790996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1098956382188863502) (lf 7986798663) (lf 7986798663)) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 734172511369134104) (lf 1106053) (lf 1106053)) (node (lf 4362346527) (lf 963857190132301854) (lf 4362346527) (lf 4362346527)) (node (lf 14564335815) (lf 1130522263658627092) (lf 14564335815) (lf 14564335815)) (node (lf 15638257863) (lf 828740400520232974) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 954870336271843392) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 954858786970566702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948557) (lf 1130537658029604902) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919587536) (lf 9076770944255903072278) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82814444134824463330082835) (lf 8264952076524132401176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 918839885556187200) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 1130534364192292972) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523751489) (lf 972878680487821360) (lf 8523751489) (lf 8523751489))) (node (node (lf 31338296188949) (lf 7822284264148849655836) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107765) (lf 85221278351368) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 9076473701182937939980) (lf 15101321375) (lf 15101321375)) (lf 3424567))) (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 1130534358420930582) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040943787) (lf 9076734911060837531662) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 117658683949142) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 7822338320538517733428) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 138005084799024) (lf 51132995510293) (lf 51132995510293)) (node (lf 134705476960436) (lf 118753161773088) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117108525670547) (lf 918817892102406168) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1080969472141819968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 5534662808028219293704) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 1098997064119550000) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 1008892086760243228) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341879) (lf 1107970729612066824) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 8707610877302113878028) (lf 843877) (lf 843877)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 864780749256523806) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 954857687324721196) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114947084) (lf 129752774836256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 7674584206371291693076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911371) (lf 8264843990133075312664) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161333678124) (lf 1008905281033994292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002018649834406036) (lf 1130522266879852612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974953) (lf 1071971067906097184) (lf 974953) (lf 974953))) (node (node (lf 30238650343447) (lf 8855446045267516456984) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 116556688949326) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 7969669054559328321544) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 9076897071433748742214) (lf 3473693) (lf 3473693))) (node (node (lf 85835946946058649289785356) (lf 7822230222052832739358) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624304824) (lf 1062934733606715404) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 9002947933666353479692) (lf 1876069) (lf 1876069)) (lf 3539287))) (node (node (node (lf 13355786375) (lf 864790095440904244) (lf 13355786375) (lf 13355786375)) (node (lf 127555698213000) (lf 8855256906177794457646) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028331806735) (lf 91269867372582) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211053) (lf 936831191234117654) (lf 7584211053) (lf 7584211053))) (node (node (lf 5436088335) (lf 774702704026288152) (lf 5436088335) (lf 5436088335)) (node (lf 99517816152213) (lf 1008906378532208694) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 972891879123910736) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 7674737337554715590692) (lf 1024123) (lf 1024123))) (node (node (lf 6715326495144419672198) (lf 774704906136551452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 117656200904790) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 7969930263337716285448) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 86440483642843358226989070) (lf 918821190637289502) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11953940565910645915652) (lf 1044920335231418382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 738668406630514702) (lf 15906676901) (lf 15906676901)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 783715955561054232) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 1080950780309930014) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564253833) (lf 738675561106538518) (lf 14564253833) (lf 14564253833)) (node (lf 16040911015) (lf 1071934784022118414) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 105564056027200) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 1008901982364893230) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 107762541953072) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 9076897045045469675542) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 7896026202248525037592) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1080969471202017344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384981) (lf 1130538762373087342) (lf 14564384981) (lf 14564384981)) (node (lf 8389533793) (lf 936856480001851440) (lf 8389533793) (lf 8389533793))) (node (node (lf 48932092846101) (lf 7822338307344378200092) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559221) (lf 882790748243132424) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 828739301008474124) (lf 6510288977) (lf 6510288977)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8264961094718503436332) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874766004360) (lf 137999849668640) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 68727060930605) (lf 9076861011850404134926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 123158389571680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 918833288486420532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 1130512370469748792) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 134148203610144) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136316053) (lf 918817895323631640) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 112158508171340) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (node (lf 3457291) (lf 1099008059235991600) (lf 3457291) (lf 3457291))) (node (node (lf 972861642219094152) (lf 85770363699228) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 85221546655756) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 972854491231944716) (lf 1876163) (lf 1876163)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 107212987940894) (lf 1006706695) (lf 1006706695)) (node (lf 11208532105) (lf 1008900882987483180) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 135248185573408) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 1098959680723877908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95667109314694) (lf 6346391613663047041048) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 7822284278442500816950) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1130537660042870852) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 1108004263508508704) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447049751) (lf 1080947481909264408) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 123153758814286) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 936823494652723208) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 8781713142954398154832) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663780156267462668) (lf 7527091324072197799966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953551032) (lf 1130485979371716622) (lf 12953551032) (lf 12953551032)) (node (lf 7047258149) (lf 9003074034455920082956) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 1080962877555081268) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8265006131814288850990) (lf 11745468587) (lf 11745468587)) (node (lf 100948774286038799349235726) (lf 1130511269750145062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856716849) (lf 7674584207470803320854) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435924489) (lf 774702707247513624) (lf 5435924489) (lf 5435924489)) (node (lf 103915996881045) (lf 954863184882860086) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1062963871671484496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566573) (lf 9002947946860493013028) (lf 8389566573) (lf 8389566573))) (node (node (lf 7896026205551489900678) (lf 6715425576528734748700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 131949852065904) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 9076897037348888281096) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 86441664369572064459407374) (lf 918821193724297246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 882783596853854222) (lf 1892455) (lf 1892455)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 878307490654584856) (lf 1597575) (lf 1597575)) (node (lf 6509830169) (lf 7895990184446622285868) (lf 6509830169) (lf 6509830169)) (node (lf 14027366537) (lf 1130504671606538262) (lf 14027366537) (lf 14027366537)) (node (lf 1908841) (lf 7969822180245194080270) (lf 1908841) (lf 1908841))) (node (node (lf 5167620109) (lf 1080976073842098252) (lf 5167620109) (lf 5167620109)) (node (lf 26941189349415) (lf 95665968349230) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 114359611818032) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1098968476816801824) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 819738703521300504) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 954868682440998976) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 5239505895649074839560) (lf 15101272277) (lf 15101272277)) (node (lf 794689) (lf 1107994367903711280) (lf 794689) (lf 794689))) (node (node (lf 84626873552489231146975240) (lf 918820094346887196) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 972862740790706184) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 1044912086343483404) (lf 123710025179345) (lf 123710025179345)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8855301941074556616748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 107762541953056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 738671705165398036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 10939777148) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 98964368638004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 1130531062167699512) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 1107986671322202144) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6641530511650192507012) (lf 83571205849112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 954875279644983372) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 666607513789169672) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 8560226100085774745656) (lf 3162391) (lf 3162391))) (node (node (lf 237595) (lf 774706005648179230) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 85221546786828) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 7674674273965792755724) (lf 1892547) (lf 1892547)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 94568939765804) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 7896017207143898185774) (lf 15637733513) (lf 15637733513)) (node (lf 121509793800333) (lf 882795697320525860) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 9003056024455457079316) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1006739465) (lf 711652309242986520) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 864791192335286326) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1130522267014070342) (lf 65426781003799) (lf 65426781003799)) (node (lf 958521) (lf 1108016358136594464) (lf 958521) (lf 958521))) (node (node (lf 87421443301511) (lf 7526983236581629083676) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 1008922873085821012) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 7674584199774221926408) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 9003056061838852423768) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730829) (lf 8855256897381701435422) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 1130494775464869902) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 666610813397794830) (lf 7852564549) (lf 7852564549)) (lf 3408225))) (node (node (node (lf 1188963496369373188) (lf 878307492667850806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 8265060175009817395246) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 1130517866820010022) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 936831191234248726) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288604681) (lf 783709903281045528) (lf 3288604681) (lf 3288604681)) (node (lf 9002857885867424759956) (lf 963870384271835190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1062968269717995608) (lf 1777753) (lf 1777753)) (node (lf 1040509) (lf 1062940778772693030) (lf 1040509) (lf 1040509))) (node (node (lf 13745439023113) (lf 8264952078723155656732) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 698134917183275016) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 7674485122781442850828) (lf 6510338079) (lf 6510338079)) (lf 3506479)) (node (node (lf 999886538786652302) (lf 1008893184392675358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821735768159698950) (lf 738675560972320788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1044913185855111182) (lf 7047274535) (lf 7047274535)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 107212585271320) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 7527082324569524437036) (lf 1351843) (lf 1351843)) (node (lf 15638143185) (lf 1130522263792844822) (lf 15638143185) (lf 15638143185)) (node (lf 1908967) (lf 8560226076996030562318) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093899) (lf 13087244366) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060943) (lf 7822284277342989189172) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 138004279394352) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615636) (lf 1107976775717404704) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 86321931657363) (lf 8265006119719660945432) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 8855446067257749012544) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638552) (lf 7674476113383164837896) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3449251) (lf 1071971067906097200) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 954848891365916700) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 1071941932593037320) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 7674584201973245181964) (lf 123709958095064) (lf 123709958095064)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 107212853723164) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 138002668584992) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152652) (lf 972858889278324756) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 25840603750411) (lf 6420169582758764707864) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703087) (lf 954862085505450036) (lf 7583703087) (lf 7583703087)) (node (lf 121510330671253) (lf 1130538758749208632) (lf 121510330671253) (lf 121510330671253)) (node (lf 974965) (lf 972886377069330464) (lf 974965) (lf 974965))) (node (node (lf 7822230220957683957892) (lf 954846692342661144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 1080976069077368908) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 9002677715489687502856) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 9076861041537218084932) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 8264925058224903012382) (lf 1302683) (lf 1302683)) (node (lf 4362543153) (lf 1130511268005314572) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 7969930265536739541004) (lf 1925283) (lf 1925283)) (lf 3539285))) (node (node (node (lf 4765048839) (lf 95668451377198) (lf 4765048839) (lf 4765048839)) (node (lf 15637880969) (lf 7084369475098456277038) (lf 15637880969) (lf 15637880969)) (node (lf 8117504253868195217548) (lf 972867689868099620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268718) (lf 82466593570838) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 2214715401) (lf 711652312464211992) (lf 2214715401) (lf 2214715401)) (node (lf 64324987297813) (lf 918834387863830582) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1071965573368102982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 860249) (lf 1062939679261065252) (lf 860249) (lf 860249))) (node (node (lf 118209782161559) (lf 711654511353249820) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 1008923972597448790) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 972852292208689160) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 9076861061328427384936) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873420) (lf 8265006123018195828766) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042086981) (lf 882790748645785614) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 7674521152677973508110) (lf 16443580645) (lf 16443580645)) (lf 3211625))) (node (node (node (lf 1253513) (lf 100066497904694) (lf 1253513) (lf 1253513)) (node (lf 26941055082509) (lf 1080959575597367342) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1062940781927301158) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107217) (lf 9076626829067826954262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389081661311385608) (lf 783709906368053272) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 1499191) (lf 1080963974583681078) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130533264412213352) (lf 6510288983) (lf 6510288983)) (node (lf 1040497) (lf 7674737338654227218470) (lf 1040497) (lf 1040497))) (node (node (lf 48930482233367) (lf 7822239228152575868956) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575917) (lf 85221278220296) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 9076464693983683182604) (lf 8523604047) (lf 8523604047)) (lf 3424565)) (node (node (lf 2214846493) (lf 954849990743326750) (lf 2214846493) (lf 2214846493)) (node (lf 14027382981) (lf 882790749048438804) (lf 14027382981) (lf 14027382981)) (node (lf 7986798631) (lf 1107963581577822222) (lf 7986798631) (lf 7986798631)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 878287699444989976) (lf 1138821) (lf 1138821)) (node (lf 6509830175) (lf 8855446048566051340318) (lf 6509830175) (lf 6509830175)) (node (lf 15638077639) (lf 1130531059751780372) (lf 15638077639) (lf 15638077639)) (node (lf 15638257831) (lf 936826793187737614) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 963877535526600768) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 8855401021365870575662) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 1130538757541249062) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124990160) (lf 9003056025554968707094) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10134659219) (lf 810731504132325400) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 954868679756595264) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 1099008061853302892) (lf 5973385241) (lf 5973385241)) (node (lf 1024113) (lf 1044936275599491120) (lf 1024113) (lf 1024113))) (node (node (lf 48930482233365) (lf 8265006121918684200988) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094009373) (lf 137997836484616) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 738667307118886924) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 783715955829489692) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 810742499248603180) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1044949476048404616) (lf 1130537656955863062) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15772246187) (lf 8560262105793049591822) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 123156242071648) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 8265060178308352278580) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 135250333057072) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 127550328537120) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 8265060162915189489688) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 105561572999232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 639585916024897544) (lf 1007711) (lf 1007711)) (node (lf 3211529) (lf 1108004263508508720) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 1008892086894460956) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 1130538755527983112) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 828739301008605196) (lf 1892581) (lf 1892581)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 1080971123556745246) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 963864886579478572) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 138005084799008) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 9002749779680795328532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96217938911367) (lf 8855139800492854706200) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 1080962874937835572) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974937) (lf 1098992666072973344) (lf 974937) (lf 974937))) (node (node (lf 47830836387863) (lf 1008889887736987672) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 1080981565829988430) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 9076473698983914684424) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8560262142076933308496) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 8264952079822667284510) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115624304824) (lf 1098963530625744908) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 9076734909961325903884) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 918833290969448500) (lf 10134610055) (lf 10134610055)) (node (lf 127555698196616) (lf 819750798149206062) (lf 127555698196616) (lf 127555698196616)) (node (lf 61028197556295) (lf 137999849750566) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946225) (lf 972859988789952534) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5436219407) (lf 7822194189957278826520) (lf 5436219407) (lf 5436219407)) (node (lf 101716973625493) (lf 100063880265782) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1130522267685158992) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 7969930278730879074340) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 774704906270769180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 1080987064193646688) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 9076734907762302648328) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 86441664234464075638292494) (lf 7896125284738862252062) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14295867589) (lf 1130531059349127182) (lf 14295867589) (lf 14295867589)) (node (lf 16443547845) (lf 747675606019473422) (lf 16443547845) (lf 16443547845)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 810737553325326360) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 1080950780444147742) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 1130494776001740822) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 1098956382188994574) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 107215269625920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1008901982499110958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 138001863180336) (lf 5704933395) (lf 5704933395)) (node (lf 16577880275) (lf 90163174998048) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 8264961083723387158552) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 105561438404672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1108019656671526939) (lf 15101272279) (lf 15101272279)) (node (lf 8389533761) (lf 1062957271447273520) (lf 8389533761) (lf 8389533761))) (node (node (lf 48930482233353) (lf 8265060165114212745244) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 891797947497889800) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 882782497342226444) (lf 53332287299617) (lf 53332287299617)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 918823944650850332) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 819749698637578284) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 10402267168) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 9076897040647423164430) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707914) (lf 131952335093872) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1071952929991475342) (lf 954862082686828596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 117112149942421) (lf 936849887965347896) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 135247849455648) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 954846689524039704) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 112158642389068) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 7969633025762309292040) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 1108015258624950320) (lf 3408145) (lf 3408145))) (node (node (lf 972878684850667656) (lf 7527046288075924013086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 137998104789004) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1044912086343614476) (lf 1876131) (lf 1876131)) (lf 3539277))) (node (node (node (lf 1543577607) (lf 810742501865848876) (lf 1543577607) (lf 1543577607)) (node (lf 15637733541) (lf 1080958476891324460) (lf 15637733541) (lf 15637733541)) (node (lf 114912724033677) (lf 138005219033120) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 9002839851673342902292) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115988618) (lf 6420178589958019465240) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1130538759554515012) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 1108013059601661984) (lf 7986683961) (lf 7986683961))) (node (node (lf 84022336846697872777953286) (lf 83571340443672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 131949717749838) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 972852292208558088) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 9076861048134287851600) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 819741998834958366) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 85221680873486) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9076861010750892507148) (lf 7852630117) (lf 7852630117)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 98966986260532) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 8855301942174068244526) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 891803996086911014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 8560036930209727168534) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604685) (lf 6715398552731947221016) (lf 3288604685) (lf 3288604685)) (node (lf 134702322458773) (lf 8265105215404137693238) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1071971070926241872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566525) (lf 9076734923155465437220) (lf 8389566525) (lf 8389566525))) (node (node (lf 7896026205551422750854) (lf 7084360458003596869660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 85221681618958) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 639588115048153100) (lf 6510338135) (lf 6510338135)) (lf 3359023)) (node (node (lf 105014031999119) (lf 918821193858514974) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1130538755930636302) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 891790796242812942) (lf 7449944167) (lf 7449944167)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 954852741401444376) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 8264925065921484406828) (lf 6510092321) (lf 6510092321)) (node (lf 15638143173) (lf 1130511268676403222) (lf 15638143173) (lf 15638143173)) (node (lf 1621357445551800420) (lf 9002839848374808018958) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5167751181) (lf 112163273277516) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349391) (lf 8264961099116549947444) (lf 26941189349391) (lf 26941189349391)) (node (lf 16309182611) (lf 118757658394672) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 1107975676205760544) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 7527136356769936703512) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 954868682575216704) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 630578716770140168) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 972891874627551280) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210772) (lf 85770229104668) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 1044920334828765192) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 1062926485121400844) (lf 123709890961617) (lf 123709890961617)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 89620667662364) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 864785694777147436) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 108862053597216) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 81367081943060) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154370575) (lf 13087260796) (lf 3154370575) (lf 3154370575)) (node (lf 3288719405) (lf 98964502855732) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 1062950677531951160) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 936856480001851424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822122132367603810436) (lf 83571340066840) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 963882478765523020) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 666607514862911496) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 9076734934150581715000) (lf 3375385) (lf 3375385))) (node (node (lf 253979) (lf 783713201815928862) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 7674728317161321299980) (lf 1892515) (lf 1892515)) (lf 3539279))) (node (node (node (lf 4764852231) (lf 107214061289518) (lf 4764852231) (lf 4764852231)) (node (lf 12416491657) (lf 8264952088618760306734) (lf 12416491657) (lf 12416491657)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 9076843000750429503508) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2214715405) (lf 8264852997332330070040) (lf 2214715405) (lf 2214715405)) (node (lf 29140480991253) (lf 864791192469504054) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1044943975603830854) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 1108019656671526944) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985504407) (lf 711654508266242076) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558540946620442) (lf 1080980467123880020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 9002749773083725561864) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 9076843038133824847960) (lf 3178789) (lf 3178789))) (node (node (lf 846763051944411276) (lf 819742001921966110) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 85221681004558) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7674512145478718750734) (lf 7852564517) (lf 7852564517)) (lf 3490145))) (node (node (node (lf 10268778631) (lf 963877534855512118) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131685) (lf 954858784151945262) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 1130522264866586662) (lf 5436465229) (lf 5436465229)) (node (lf 62129454063665) (lf 972859988790083606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088329) (lf 7822203197156533583896) (lf 5436088329) (lf 5436088329)) (node (lf 9002839869819446395028) (lf 1008906380411404342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1130537661385048152) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523849841) (lf 1098969576328527910) (lf 8523849841) (lf 8523849841))) (node (node (lf 31337759301653) (lf 810733703155580956) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 698136016694919176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 666609712812425228) (lf 6376054863) (lf 6376054863)) (lf 3522863)) (node (node (lf 999903581552459926) (lf 1080950779504345118) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 1062927584633028622) (lf 7449927751) (lf 7449927751)) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 89620399243288) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 7822230229749414133804) (lf 1368227) (lf 1368227)) (node (lf 14564335753) (lf 1130531059885998102) (lf 14564335753) (lf 14564335753)) (node (lf 16175145189) (lf 8707800029585975410702) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835723) (lf 13087260750) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049777679) (lf 8265006135112823734324) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 129752774836272) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 101158828245024) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190675) (lf 8855301930079440338968) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 1008911877969543232) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 8707493781512778776584) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 1098992666072973360) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 963856090486456348) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 1130534357481406472) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 8707601870102859120652) (lf 123709958095056) (lf 123709958095056)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 918828890439909420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458639373) (lf 118757658394656) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152620) (lf 1062930883167911956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43432789794827) (lf 7084252369413516525592) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477613) (lf 963869284625989684) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 891820488761327684) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 1071965570347876384) (lf 7986913385) (lf 7986913385))) (node (node (lf 7822230220957885309060) (lf 8265105198911463276568) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 1080976069211586636) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 675614713043927048) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 8560262136579375169606) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 8855220868584682405918) (lf 1269907) (lf 1269907)) (node (lf 4362543137) (lf 936833944040112140) (lf 4362543137) (lf 4362543137)) (node (lf 1990851) (lf 8560226075896518934540) (lf 1990851) (lf 1990851)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 95668451393582) (lf 9597689991) (lf 9597689991)) (node (lf 101166211170440) (lf 819750794927980590) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 828744798566613014) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288457225) (lf 6420241640352802766872) (lf 3288457225) (lf 3288457225)) (node (lf 93089501971846011145191444) (lf 918834387998048310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 1130534361642156102) (lf 119311441649815) (lf 119311441649815)) (node (lf 860217) (lf 1098968476816900132) (lf 860217) (lf 860217))) (node (node (lf 100615985488019) (lf 711654511487467548) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 1008923972731666518) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1062924286098276360) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 9076897090125446414440) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 8855301933377975222302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565911115702338) (lf 891797947900542990) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241445) (lf 8781325797102559870990) (lf 15638241445) (lf 15638241445)) (lf 3228009))) (node (node (node (lf 1138699) (lf 107214598553654) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 95665833754670) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965261) (lf 1130533259983028262) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 8781587010278994346006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389090458612383756) (lf 783709906502271000) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 31339772796967) (lf 100064014860342) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 1130534363923857512) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040481) (lf 9076770953051996094502) (lf 1040481) (lf 1040481))) (node (node (lf 31337759301641) (lf 7896026204447548293148) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 738675560167014408) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 675616912067182604) (lf 6375989279) (lf 6375989279)) (lf 3506485)) (node (node (lf 2214846489) (lf 954849990877544478) (lf 2214846489) (lf 2214846489)) (node (lf 14564253893) (lf 1130511268542185492) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 738668407435853838) (lf 6912794663) (lf 6912794663)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p23323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a2491c1bb072e077404d8f6300423c1c08383770a7607da274c4e9042a084c59086f5163d13a6468813f118a085c40c8021024a048c2748938918b248437a89228e1f105420c85a1083601e403d807d071e0f2c1e48257075e0ec4145828908ae196404d90570192404232cc70f118912ee20a84190b42106c03c807b00fa196425d83d3027e4104821905f072e3fac1f6809b0bd60a3a25dc4150832106c1e9807b071e0f2c12b828b05123fac2298569097602ac0419010a0bf0f4c09f9041072e41447f5828a8cb30f4c13685a32082410c7f583ed0b4e1a2c32c45a386ba0d941e445a18b4614b42d0505d90061e3e1ab87950f1d13a624a858709d11e163f48784a0b70af408c8e4ca0b31ab43548914927324fc49c890f128e241427c869b0d5a3d6a24bc3d30b56125c1f68569024a131282bc3d30bce0fb42b484bf1ec541563519010918b414c46281fd11ad414e0ff820912b141462f583d3014e0fb482885691ec541461e985eb1fda04941f648d1a09e414410b820711a1414682788d7040a2472827c1ff042a084c4ee504d8d661ac418f84eaa09703340fc491b9236085c49f5049a08e412410b8947120a1a6c49c5049922e11f448e5047842a084c5898a9f0d362c7a808d01101ca03ec7078e0b0d7e3842822c5350a5a0a3c1b29035200207dc08381d6a087029c2b1813ea08315a42b0813ea07f06ec0ee49539172254c09fc13f042e085410888be92a716142cd48b992a6084c102820f1171254e4a988bf03fa23424a9c1ff0412254a81ec0e301ae36aa81dc083015540e60e081bb0155404680880e31c3a386c36b8e22a06f020c0655011a0223c62799c0e501e203ec6b84f0781363d8c08480209e0b3ccc07d8f051e0d40d6110826f004140ce7b6834d026940c6181823ea05f0ebc1e1502d8526196a815c0130b8540a62ff902787a20fc2812c0f71b8d408e1e8805d07e540861648376a03f087c30685c2a03b017c800501b8eb21f9e3f687268ef31f9c3bc50198c2e08f480bc65f0fb540563cf87eb0e49404e008801701951fd63fa87bb8fd21eea808cf1f0d7e3c82347c5c30dd21a3c2a44ad386760ccc569500f879e0f8a806c75720171fac3cf5009843208a2803c0ef01f636fa802c0e901ee03d46d55003879e172c1f1500184da02240644fff9ffe03cc06c8df09fff35bc0738d909ffb041c09b40af815e001c0594ffb88fa081c07f4777876a1dda7fcc56707ce11727fbc1b7074605140f44ff5836e0e9c06181ea9fe706f40fb4fef8af606dc0ff814703ce3d2e26c8f2b8e3a1d3a791c8c703fe256a5b4c7070dea2da24d1c2150422232438688c68e331c6410487048e33269438389a28e1f0854108820711711c164a289470dee252237dc6fb16422c7437b8b1e8df71c145b486fb16cd1c16382870f16d50f364a289470e1e247209fc13f118a083c48e413f8412084c4c341398272002409f43cb879a0d641e544e380061c6438b4087802e021c0b584e30a910fee03783fa9e1705ac04181f28e771fa439d43fb87aa139c30783fa9e0f3c8c78386cf1e553c167858f050d9a3c9a785c6e30d963c2a74cc05301d203ac74c8ea09e9317341144e9981d603a40278e5d01d603a40768ea301d603a4028804b07aa3a643098fee9e6f0c7c7f24efb8c1e1a3418c86b685a30b441bb4ef99df21b2c77d4eff8dc61b3477f4f3585920c8a799cf491e663cd43658f369e933d247a386cf1e953d2637186cd1e913fc6083816a9fdf101c1fd8ea7080a139c75286cb1d5d3fb61e9821d009200827f5c5e308a60fb25f6cbed17d615227f4cfe70fb91e6e3e8879a9fcf1fb43ac4fe58d1a1ada7f1c1070ebb0114177813a8e371c6c3ae408f8382023a7e9cfb117ad1d2e7e9874a9fc31c7c3a84fdf8c46195a7eec21f04913f6e08681649fb3041c0b24fd78906166a7b3c5651ecd3f561cb81da9fa71ff43e9413182623f4609280209f9f16e434f4fcd84da0ac20edc56903b53f2e2b384c29f930f541fd4fc783763eea7e2c21f0c2609227e1c39107913f062b1848308b93ee60dd8fb88f631ff43d84fbf8d1a1a727dec7ed0f311efe3fe87be8f6b1d043ea471f8e3e1ed23b4c7f30ed11c7638e87c29f7715ac7dcc39103b93ede3cd87d10eb53e661c78f98814f15ac0534fb58efa1fa43a14fb38f321fb43ee4fb1837a07040654faf8efa1fa43fa4fad84da0ab27d5c5a70d653ea62d985b90cad3e9e2d385a90cad3e9639087f89f470e3c1e14fa1869a0f0a7cfc3491ed53e7605181dc9f37088411183769f3309b41464f978ebe1fac3cb4f9586ba0ab27c9c71f0e6203fa3a0c7f30e813e46116839305113e3e08781f68ef71fcc3bd4f8d87ae0f642a44f8b858e0b8a7c4c68d0d413e1e24684d89f0b06d42af81c89f070e540948f629f0307740ec839502753dfe163830e8eef06f40ab81f68cbf1fac3af465d8cba16c432f40d1816e37a2067c0cf001e0342391c7230eed3df615187ff0ee71f943b9476f8ffa1dba7bdc10700413de60de81f88fe31fcc3f84f7780be032a7bac7931ee71ff43a54f7190021d4e3ec87529edf0f0c1ad83229edb0d1c7b5c38d07853da61c9828a814f06ec0538f67872e0772390c7210e8d3d960da809303961cbe07f87410fe61cba0edc1bb0256076a7b1c1bb03b5) (q (ReplayFast.packedGroup 6 0xe540e9858703aa07c41488087039e07e404e821683ab23442c3905f027e0d7c1ac81f303aa0fa407d80ef1b0636f425e8dba87d30fa40788f171e2212f473a43e99b0236a425e8dac83ab0d7c1ad81cf03a90a4603d810b0e1e01f403c84150836106404283cd20be04fc1ca822711a2100c0e9858706be0d640f883e9010e1ad40e781f8844f17ac11a42178522085c11343e9863e0c64130421781ca085c7048dd5030e249c23b893083f301f482f8419082a01ec05683e707d2115c11a86a503f1089e7248f171e22089c790429181f6038c70d8e191c4a375c113c187099e246a0fcc1f901f6038c70d8e231c3e38043ac8dd683f307e47248f171e3e3b6c251818705ba240a0fcc0e51c1e37fc7048dd5208e0b742c7890483ab14dc0f88083022200820e9c13f072a417c468836106be0d641e98ff303f2074c11381d50106008405684490521089e09f83d303b215a42b58feb07da17142f385eb044e12bc07890491b6512be6d58e491e2e3c7c78d8edb09460b741418a1e83a70f4c08381d301160082113c0ef044d074e1ca836106be074c09d84af0a910f361c8838d0e321a2c34485e30c4619141f384570d4a0f3238cc9a30e31245e04180a8869f1a3434f42f985f20d3a113c0fb044e36f46ce8dc11af637143acc27f030e128c4734249876a0edc124470d8e1a247c10288d8810b105420c85a101091c360ff821313bd1ae61d983208c4b041c0b3445588f6115225ec4d102fa246a24bc7a90fe61eca10bc217042a11f448b44558176193c71043eb87620f1a114c5f30bea3bf20eec219005a0a0c11440858832100c20d841507a601ec03e808508aa06f41f584bd03ae07742b4856b1fd6415c1f685c50bd6125c113c0ef200e36746de8dbb1b8217cc10c83d10cde09fc30b87dd0fb61fb43f587590f3e08a4113800105aa0fcc09d84d1020e360a1f5c3eb097b1bec09f43eb837a07742b580f101f636b46d7905707d51156468865903763eec82b83cd879a03c407d8daf1b5a0fae36b8db2879b125c07790071b7a1b5c6e240879e6640f46ba80ef1c0d021608584190836105403c807b00fa021c042428f8d1602ce3118644810f0da41b380b3027e234482f83b5076e021c0fbc0830199021e1e981f71ec60a3c808826f0b0e07d4083808700410a3e1e985e720ae12fc04e802102460d3c31286a281670eb41d783b10cb204940fb80b3003208742e0821f0b5e16dc05682610d660f9c1a3905483ef0f4c2b4845507da415c2d585a70d664042092c083019102ce1d886591ec60f4c05980ad00420f9c1f4845702461a941d883af0d1612f432e870c81670ec432c8f63075e0eb41b18017013a415c80880b307d607dc2d886090c8a04920fbd0110d6616e43228661024b1a2c14783cd097902ce1e983ed027617ac1a382f2810b042c20c841b082a0f4c03c807b00fa049422b80ad016640e482b8019010602141e488d103ee1ae2491c083015907de0dd85330a763d8c0fb81f9020e020c01041258d16049235cc1f303f240441bb8587063a09ba092c3c902491ad600b8f0a84df1ad42d986b88217042c1c7826f0df70ec41e44291837a3e3c2a4426f8e1e042c1c7826f0836105403d807d0cb20a4437d8689097b12f44a2820711b112f60ff8215140d0a4605381bb07a6075c0ee84bd1fd60fb42f582908df701ec085838f00fa1c3c32c80a720ae09bc20c841b082a026c386807920021bec064491d843e1844124470f883210542d0470d879a0a3a37dc3af1f46094415644e99e46082427446258d1a3c12274c8c703fa236225dc3af1f990f361e6849701c619ac70e44979e3e3c6436b8f16879b19b407286691c150a3e14780e501f63832147cf1d01c63882085c419082a168420c840307a601e403d807d027e23440dd80a7072e042c29690411fd60fb42f583cd051e41141b281f8879b01ec1e9807d027e029c03c84030832042c82083ed0bd63fac29683970376234404d828b06ca09b482541258df6085c10a88c4821704fc1cb80a720ae06ec82f88d107a607747b1809b0042125c092810702160fb42d384bb03ee13ac1e644bb827e0e5c7b1905f0376077404d8021020e234425d836504da3c1a25dc13f072e23442c381bb03ba026c7b1905f12460f361da86bb09d109be20c841507a601e403d807d04de16f42d484bb079a04fc0dd80a7072e0fb42b481dd1ec6026c7e843cd87a60f342cd89530a7a029c1cb8f6701363d8c7e883ec879b0f4c1e644bb84de188c312838f0516095c1e543cd8ac2158c1f6426f8832106c20a83d300f201ec03e85a109761824137838f0796168c1e4825706820ec414582890d66196422b809b0b821a3424b802084df16841e9813f11a2417c0dd80a7072e415c387836b06ca09bc81a826d20864144296904103ee3fac08382f90d161c3448e82130799247648e8a9f14da2c74589904720b51c3610b821512421c3448f470f872e029c1e9870f20823fac1f685eb05151c3e30483d312460edc33044bb882a10642d083d300f201ec03e84bb20861c3c49c813f11a20ed4491905fa0be085c10a8812a0bf22241098818a0870d941ae837104de40d413685a3027e23447b181071e0f03340f94939882a10642d0840307a601e403d807d0e1e04fc0dd80a7072e07747b1809b20ae) (ReplayFast.packedGroup 6 0x1fb62e586168fd71ca43af47e9887a400a3ecc7d90eb11e363c685ff05321f623f2cfa90d611f5e3eb80028fc716147bc41d98aca07623ecc7a50e2e08f23ebc0e501f637fa3e8c61120991f3e0dd8f808f9b0e1c7b243e38bea0f8a2e3c5c71d210a7e2fb829e8f973bfc77c47c980a2254a3e3c05d1b8912f61e884bc8d4b017435247ad84323d223d5c21520a507260da81c883cb06dc0f241eb836e07aa3cac56b1f391bc637286f08457086411541cb836a072a0e6c1b5039907160da81c4838f06d40e343df879e0f7a1f0c3cf07c107b60db81ec83d306dc0f441e7836e079a11cc21b04710fce1e883f2847b086c11e423b843608ea379c6e70de50fd61e883f4820b1e5408247558f2a1d523a4c7950e911ea63ec87d68f231f643d6473d8fb21cf2395c7910e551e8e3e887a281031f94040479f8fca1eaa398c7e50e611df63f4877c8e671fcc399472d8fe61cb23ccc7f30f511e063fe87808a571f3c295478b8f9214aa3c4c7cb0a551cce3e3852a86af1e2c1ab472d8f120d5a082c7330209020639680808f1b17fc02e8463204d1dae0dd8f068ecb015c77442918a160a423afc05d1345092610f8248844f087411341dd8ba607723acc05d20511ade2bf8ff48d470ebc7d145a983763d9a088c1bf022110d61eb843483af06ec0eb41d9837607620efc1bb03bd08d610e823487db0f4c1f641f5837a07d20f9c1bd03e512760388fc4817b0dac1b28322800702f4772800300ba127476c415182a2008205ec6a1017a103477344cb8cc6195a05ec0bd09961b8c36586d71dc23bbc77684e71df50f96083876a817b132c05e8ee10d4239b42d4805b1dca10341f245a98b5202f635082511cda3b6405e90008b9314ac1ab875f0f9902f602c80bc8b5302f46d742f98066190a0a7c135002e02a205ec6a1081a000e26586b71f1e3b8400184cb0eb2138449c4003800639b405e8f0a82070d8c1ac82f8817b3b6c7368ee50996127476c8dc51dde040c2e285c90b9602f47768ee31dce12fc34685a90d45040e77284cb000617cc1e881030f221d944d18149029d1d1e3a383570ebf1f643c6473585aa04ea001c4cb00061ade36e8ee68007000c2658f8f1dc23ccc77786b711a11c5e3c887648d6f12e41758f88894b0bf4266816a87e30c441bb40bd8d42132c2e58d548007132c36e8ee7093a3b647228ee5017a39b42658edb00062342081c4cb0be61f8c7dd40039b8a3bbc08184cb0be60f4435084190d1a3b8c2e5803300060bf41f18eeb0c121adc266814e87c7086c1f140038996172c2f98003017d02f6722814101790f8e14d866b2031090680b8616817b1a8476d8ee7099617cc1e884191dc6172c05e814f87e61e8c3e887e1017f19d430b40bd9db6086c26585f3099a02f44d1823d05fa1ab414d8f231ddd02f63508ee708323b8c26585cb0be6316c62c86c507c5000e10d84cb0be60f4435087dd0fb61fb43f587170e6a1d7c3cf8003029e09041f880bd052602fc02f8e00893b401c12886a087cb1b8c77343e380660f443b087650fda1e443cc87a507c60f941f983f1094a12742bb842f0f8714ac3e184d8a07b1ad430b4fbb9f76185a791cf231dd5190e1e785cb0c8540068008ee69fd70f447f543178c220c5c7f25031879e0f9211fc21b047d3bf610d85f51df924e618c826e853f086c774829f12713c8e26586091e4540463048d9ca00f132c36f8ee0a0031b742654ff1804e062c03a4feb89a20fca323c21b0c8d3f4629587c38f861fa43e44fcd8b9617bc33586169f7719d42654f8f8dbe132a799c6c509953c8e7f288d09d2319bc30b44ad895a1522712c1a71c491e1e3fe878706ad355620c8ee292a7086c4a946a19d221a846aa4f218d1a1ac2774c5f708d6409a503c5dd1f7d1a9618089a289971a946aa8ee904ba281c77044c7898e14bc2654e2380ba388a78ec38f05113c462c2859e9e1739140b98e909e0f15a40ec4f0586ba0aaa503c423140d3bf6180823e9c4b138418c81689c47249c39485fd843617f270fc5b50b6e008270cc293019937161e8830b097a268c394c7290f4536f629c859e9b5f281c7704dad843601442fec5fd206136a61e7802b07c93676311865a833f067c7f84d7b8cf6180432d4b1d8cf63f7a320c2750c812c4e3a0874c8fcf1f9c3cc4a1f805613c2503c6e11dcd268e10d85ff047d02fe0a7800303c201fc05f80d31c01254e14c823c928b0a4c06949398f461ca411e492787a217ec26783f285f30ed417c491b843602ec11e49058f3e05fc3f5872500e9240e7de87a091a31b44776476b85d604ea3acc6c51ddd1ca63e887628e33182435d870f8b72198235ad00b0fb51a9674886a181ea3b6a323c29b047913c61e785d5093e0f92277c4ef0a6e13c2321c4a107c90bee18582fa8b531b8c36b8ee105d63bb225ec5fb09ae0fca257c7e1094701d4194c7d10e510c9e19383630651112601b8922859b1a7416681f085f7086c17d43e9801200140b243cd800a059a17dc5f500b208fa17bc2fb06b60bda148c5610b06166a0b6c48303f105a60b6801102d1085e083813483f3158428a859a83e31a942d586a083ab191c2d4864283a7167420f859e839f1f943b5410b8d2e1a6458a408584d60a8a03cc08502161064201841b082a0f4c03c807b00fa1c3c1e6813f11a2))) (q (ReplayFast.packedGroup 6 0x3dc40f65063a0c60a8a832c72d0f060c32831c7530ee941863288e2a9f5f3ebc1704f6b8ac23daa82fc24305594176163832f05c1416e318855b0de1415e1aa82e2a0ab10bc2225053891a13e426c46398b06167a31ac6390c6a170a828c3410785413611682f0a0970b2417a50498e3e11ba2d4c5650b523d8c01f809b023a0082823c3a30af6053435681ed061e41163c2874ea087033c70741af8e921ef203bc34d00ee06ba820c22d05e540f61c78fa8a053124427550198b0614442ce5017885e11ba80ac0690041401e1a683ca9fc33f842375001875a0f227fdc5850eed3ece37386af058e3eca3d9c6090d611356061857f0dce194423787b30f6e1c7c39987550ffe07b426a86f29feb04540e44fdd9f5e0b8a7e2c3c306ca0a2a7ddc1331ec53ee631889a89f6741743794fa9875e0f22255c4ab0a913e7637a8b3e9f1f15946d74f8982920c3a7b5c5831ed53e061c085550132073608d81cc9ef715842ce4f6b8a1616727b0c23705591c8e39187b69ebb1e7c3a24f59941a3d3e37a8a0e8fef1fdc3cf84449e871d0439c4f0b875a0cf47b54ee784860aaa312c5651f7110c62b2903e87a30eb47734357812e02dc15b81eb1ff60c26398875084f701442ff8075202a0fca10cc5d91e1507460ce8624829700fc09e81bb03a21522040c21907a21c9c3928fe70cbe402c804875f204e0fcc13d827706120c1c0a5835709c610c40404e0180d2380279ec0671ef53ce62ff823c98b301a462c4e9989721d72700c2a90199240e74c80748fcf11ec23f89028c87009c7f887e70c85129e2538e008e53133417e87288f131c7c3c44903a01e240c3ac47358bb21cd279bc6750fd913962728fc89e5f17347854ef18bd601241f64ed3805601d26b5c5cb1de119a62f7866908c23cda01ec03d1ad63cbc07a8ed29e67176477e4f018bb2403c804843704ea248a778d031201e15542468e59888a1e7c3c446478bf2191a2ebc2db0bad38b62ec900e8baf175c11541f789423d9a01ec03d03ee10347a141f79e663ce40fb85f31c5907de7998f3903ee38b612e8f5c83ef00f47978ef103ee018c02f8f011c5a1ff432f87db1e92107c7a74dcf8fb602fa0fbcef11b9e00f4797841f08323d3c79e8f491cb21f6c780865f00ba1e3411e8e2d052607da7a4c6770c2d373e6e78f2f1e9203cc7a74f49883e00f2799c03d08463cca79bd03d204d3bbe8078fb30c2d3a2e02f80831ddd396679786770fd2373c3f687db20163a2c81380571cb13c2e016827d20113bfe01982d904553bee02c8301047d3bc601e85cb08323cf2745cf2f0cee17cc2318e599c5a3c1c1268ef082a712a43dd878a8223054c088456b9fce1f7430b44a5806a176477e82d907cb1e7438d822a807b3d647978f491de200f47ac8e8b0ad63d0c7a483e51eba3bc425285d91e1512961f28f5d1de23bec20d84a51e7a041c01a8e591dfa1e7438d822b05b23cda77dc3e51eba3bc416a8efb03461b8479c4efd894240c277dc0611e5e0954210841b1e023d3c79e805d0bfe1e3401a8e2d04563bfc3ab44a580c23d843b087a108363cf401a8efd0f3a1c6c1158efb04aa3c0402e85ff0ebe12941f94efb833a068c77d4f619f7a3bf4785c41b1e793bf601a90310932128472c819d02753bee79c82d91cb10f967788efb07ca3bf277dcf2f007b008c01e8039006e3bec79e43e5834617342f980611e5e0944780805d0dae3d841f28f3d082a3d3c33b878d1e16185a1f2cf65093212841f28e589ecb00d42e68f6720621e5c7de865f0fba08f415c86169e933e047ac4f0b9c5a1f6c77fd00b1c8a13341f9456b9eb23cbc2b58023007a00ec01c80371e7a3bc477dce591b9e3bb6250827d1ecd15ae7458f591dda38b41ea80611e5e15ac7808403081e102479e8f5d1e9e172c2fa86770c2e1fa43ee8dcf1f7a020c78382f91de2396410e8f7a8ad7094479c840f0ad53bb605a8efa9d173a2c7a48e2c9d173d946e78e8b1eb23bb4780825104aa3c2a776cf811de23bb47a18403081e3cf47ae8eff0bea3c1a776c0590106017c26885ff07e61e9438b8eec9f03095c12d8f0a9ecf17648048fb720613d9679780ef1da53d2679780e31da53cde12e8f389df7102477d4f338dbe3d72791cfe704553c2e77e8f5c8ad71b8c7ae412982520e542b58f629e0f00d42e686170fba3ef47f3900f201210dc13a84489dff10247a786771e5d3bf63718f388e6b00d4818822b09321cd277dce2d1e9e039476949a38bea268a16bc7270e4a3f9c32f822b201208f411f838105ae09ac1d0872d0f060c3a722c65f1dde1d7c00b8e449df317fc02e829b08c21f62777c5ff00ba197c776ce1904793166154860d1fb91fa662c87e8864b0ed419244b38be61f743ed8fbd2016400c23b9026895b12cc2564eeb80b63faa774c6111e6d3b9e1a183c29dcb12fc1f647e58c121f92771c4c102753b862b58dae9db710ec8014ed980b23bf2748c2eb098139b63058fc88f1b01543c649a38ffa19dc4d14e4585fa05aa3f4c02f0fd138062ea90308e5308fc39483f29b8b05241f947d79b8a1f5c6f24dc5800603940738e8e9b5f0e447b14d55894224e262dc90307e510ce2c281f4811f10cc0474c599f661fb24d1d0170fd924e63f685cb00661f747de903091a317cc81347fd80aa0a643f9c5f50479) (q (ReplayFast.packedGroup 6 0x11a42338d6a96df0b5c2a3853d0a6a150c06f80f9187e2dbc5f68cef17e60baa62bc7ad201a409a5b7c5f305ae06ec3358b6f188a40e405780230086010413a8c550b9a42125b7c5f300a602440d981bd00563f342e587dd0fb63ef4805900f204e0fcc21b846908ce40e46b58005206e2dba61fc2d703763374668845105d630fc0578023008232fc13a8c571f9a3fa43d64c4588a2115c6614c21804600ac0148c8d18a2115c604c28701612fce0028fb08f9317fc3e44be997a21d946304bc58c46182c33e865a973712fc5bec6d718c52dce586870116a1251637f8b50862f3254175c45120710b5e5be8ced128a2e6c2048cdb084233ec2f9841f19ea06fc0de82d70f2e402c77586cb1842342c3718061196e0c640d1816485af2df467689451736108467d841f19ea0b5c66482eb18be176401a81bf037640c477e8499181200e409b81a9062d25164a28cdb00a60b5c66482eb18be00d40dd81bd16e601d45e287ab18892f160b88b7d19da06ec0de8489188a13a410481ff0e0e25725b9c2eb18be0b5c66485d9006a1c9c7de8fe7206208ac24c82d50d3207c4683494585ae33241758c5f006a2df4676840519ea25145b98075031e31125b9cb7318120bac62f8b7d19da101c67d82d71992176401a83750a8e06fc29e85430e4e3ef47f39031201e08ac3d6849905aa052c04b8bc496e72df4676840719f6101467a82d71992190c4a2c04b009a424a175c2eb00762e6c0208bf317890bae16b8cc916fa33b41758cfb084210742038b9b19ea336c015805304b232dc127819300ea327c63e87251d22197c4a242eb96fa33b41758b9b083e33d412b831685d70b5c66485cb043a2df467681bf0376070401582eb19b60f54202802119ea012c0378643184230240c080750e4e3ef48188a1f0932426c68342eb8be60b5c66485cb17e6014c16b8cc9005606ec0e081bd178a31bc5f480ab1f6210dc034900f019e31f43cb82931dd90b5e5be8ced210e2df467684151736104467a82eb1812062c16b8c5f038206fc7f6802507fa336c029841319f617cc03a87250cbe402c7758c2100ce01b45f48c7d0ffa327a175c2d718be01245be8ced082233d42098cfb037e06ec36b8d07097e426a16bcb7d19da10545cd802505ae30240238b7d19da10545cd8025082633ec2088cf505d61b5c68342eb85ae30245be8ced082633ec2088cf5037e06ec25f813d05d60c5e3718cb685af2df467684151736104c67d85cd07fa336c02985f3082233d45b981b31fe21c9436b86e30d96402c6838cb71a16427477584cd05ae0c5c63e5087987e2f12776c65f04793a465ba8c2100ce037c5f44c6f81be327a61fc043089e40e261ac37106be06ec0e080ab015e01041454bf381d231125e7c1bf0382087c038802096fb2f3c5be8bc508e20dc41af828b0a8e06ec29a81c1015e02a4021845a979f2df45e284710a8e06fc29a81c100822f3c5f98be901ce327a5f9cc9f00be03e45cd4bcf9fda116c81c4b7d96fa03b45cd4b7d81b62df45f44bbf8b0207aa5d4c06b210d2df602f8fb096eb0604268827a81af2df403d8b75176a03a406b8b8500be2f5a5bac0f501de038c5ba805f17512df603d8c2f175a03640758bcf00be2df203dc35f03760d9c0de8c6f211e01f403d8257177d01ee847807d18de0d7c0dd8367037a01ec5dfc3c3117242c45d6407b977e423c20f841500fa01ec63781bb037a3a4485588b9175a30d461f8c2b17e600bc77650b181b242ca10cc0350bb242c410c50b39f622f3a858cfb7201d15ae79785cd0ad51fd608c87f49af7188c6bd4bbf977e31bc7d890b101ce2ea2858d0b1177d42b61b8836721592efe5df8c6f01de30ea858c0f318dd42be7d88beca15b0ab48434bbb804a00ac5dd50ab86be0d9c1e44fcf9f9e18fa854c46b080e2e3a5d8c029004a2ec283cc04520f1429e33e8d9ca14b3ec415550a38dc22e22850c04d080a2f8a320c4370c81427e18a82668b7316e4322508fa11e3ec463780df01d62ea2847cc6f211e2dd284ec05307e5426e177813ca1330f4c1ea84289d2306fc0dd85350a8604dc748813498df2ed46178fb118dd425e2e585cd191a01246285095832601d270fc1bf0382387a2d8c5b10c8931be06b8bd683bb31bc0ee50939f622fa24a2c1c1037a17fc3e48944a1233ec45e4508f9f6203645bb4c6f8eb60ca44814c5397be314c637508d838206f4629c2a901a530360df81bd02e206240ba8c53181a0c540b2508b80a2191a844c62110b53206844829d05323202844c5470a7a14d42a18bd305362fb2843c1c1037a034a4a2c23d128a2fa2842c56b0f59420e02e83e2a103051c0f3507f8132072a319c6330c6e170a83ec221043e0aaa83dc5531fe941e617782b2a0ef0f4c1eb845a82c70ed42c381631fe507ce2a9821120e9055e1da815703e505662c381591fe541d61c38093039541ce108882aa0b7090c15747f58aae1a6c37887f50953123427d84a88fef156c3fb905a856717a411a42af85660d94157476b82561daa838c243064d41be2b2859ea0db15947c142a38ca20a8a7b0c2691ec141ae2c185110b353df63288f7d0de53e861d78fa0a0d30e441e84f718b020eac3578f70a0cf09ac06182a28e470a8c391846e85bf0e1c7c0869b0e921fec82d427784ee0b7a7b8c14d0de6) (ReplayFast.packedGroup 6 0x1e6c81884a70932052c5bc46a184a6108c0d98ba50d922e2232dccc301ce2f72321c00301ce2f42115c0350bb240220fbcb8f17262e7477c8b80836708ac0d98b7101ad06ce0d981f70c8603e466846438cb63ec432181f68cb707dc0358642836708ac0d981bf0376196c01280270d422eec5d88bab082e09645e08bb7178e04f4177871a978f06cc350865b004a009c5d58bbb082e2f045d88259176e12fc38dc6db178d1a8616b81b30456196c38d802903ee1a8416b822b16df06ec0e08b1d850e02a238dc029005606ec0e08413177631542288c088cb708ac16b80d705d6196c06b81f70e36190c0de87a180d240da38dc37106ce06f415680cf0c85196e06b81f705ae06cc2ed86230cf618f431f8451050e1a8416b84510c0219ec311865b05261c6c154864381f2190a38dc2d708a210dc02980f918e6311479c8f971c591a8603980f90d410c5e00a902a85cf0b5c0dd81c1015602a421b8275050e31442ec8bb483ef2c7464a822b062e32440d981f70c062dbc70f41f781ae06cc0fb8417191a00ac1b88367037a1c6c3d082e717ae01a45e482ad019d2f26009801505ae176c311867b0b861a3431e863f194610dc13a82870baa31445dad00f1f6e40223d0c0d7163a32540de87a08e372c7464a831719221c6c5b7cca701c22f5c034806718ca1f1c60841f7963a0c5c039842501ae0b5c11581f6963b0b5c11584a385d6035a18bc4a300d62f5c173c22b05ae03545da80e1062d08ae11582e719220014251c1b3080e1c6c64a42e7800a01ec01f822b17f201046288043191a008c16b81b300a6128c644825317c2319465090ad053e2f5a115c00500f601040218023036608ac1738b1d17e6094c5b7805317a62f240c48bcb00ea128c392900b17d12f26002807b007e2f225e9c0df17b1128e334818909461d6a5b7c0df17bd2c760d982e70c0e2c7416b42e785ce0b5c0d98be1000a42b406f8bd285cf08ac00281b305ae08dc02882e717d62dbc8568c8117c61c9432f8647047a17fc66e4be3800a01ec01f802300ea037c5e4818b17c52dbe3408b6e97d7001403d804304560b9c039842485cf08ac16b81b3083a0b9c5f0c67b16df18047ef47d98bfe1f62173c237000a42b406f8bdf17c23be45f5422b800a01ec0d9822b080e102c01f804305ce2dbc07c8c0296df0144020802316de1c9c7de80f900063ccc6724b6f9fe203e467242e781f2330a115c1b3080e08ac0d9800500f6010401f8043081603e412982e68cd3176477f42e79986300c0018caf094a3392115c1b3080e03e463941b38366326c07a8c4083ef115c81c41b381ae01cc16b81bb038206cc1ea866903ee008c0158029004e2f3c62282e701620ff414386a083ef19a40d980d703ee2dbc1158bf516de0f545e7908d00862ff2115c0d7036619a40fb8b6f07aa08ac5e78043181908ae06b81b30cd207dc5b781bf038230347f683fd000633bc64a8c730b9a08aa606cfb117fb32345e5c0df17b92dbe16b8c45000a40e20fbc6690366035c16b81f7000a01ac1758bca83ef07dc33481b316de2fd65fa8bfd1f62190a5fec2d716fb0dc41b38b7c97eb0b5c1b88367192a2df68528bc496df07dc2e5866901ae01cc5b78c9516e201041314b7185d60b5a5b7cfb101be2f4c5b7822b80a20f8a0fbc66903660f5406b8071179e00fc11580df03ee4242115c0711f622f5c06e8c2e83ef07dc1ea8bcf008201c42e580df16de2df42f7866b0fba1f8449c8fe70652128411580751f622dc20fbc3d5179e010401f8071211a2f240fb8bcb992a190e06f8be083ef0b5c0dd8451080a02bc13a81f7009a037c3218c9683ef2f440fb8be297932fe406f8bc8973709d40574b7d9f622dbc7e68bd696e301348508be096df151c29e85350a8642ba115cc0d023208aa3d0c0e1206e2f5a334c669000a03e438dc0e11fa519a633480d70e360b5c0dd81c101f202a45b78fb716e11c6e81c80d68cd306cc1ea80d700e60b5c0dd81c1004600ac0148027179e0b9c2f1845707da02c41ff828718ba2e6c5fa42e798aa2ff42f28287046a0b9c13241b381ae01cc16b866903661c6c011802b0052009c3d08471187e06ec0e080b1050e31545fa85e307da12dc21547a180e60b5c0dd81c1188a02c414386a118aa2fd42f183ed082212fc5be8c5c8e3701cc16b81bb03821e8407c80ab05d602a45e58275050e1e7438d86a0979710dc8018c448f430b5c002803f1796308421b87a11f7a400c07c8c449797010401f800504ea1e847f387ad01ea30aa3d0cc53037e06f439387a100ea037c07a8171186e17cc1f984cd1f62059c5e481751795314e0e081bd00a601440268c52984306ec05741b3836632425b8c43708ae400c6464b6f85ae09d414387ad18a106ce02982d70376070461082d7037607040d980ab015210dc22b8275050e32348018c510f3a1c6e38d87ac836717cc5b88091036606ec0218041212e32346288b6f015e09d43d687570eb6402c3cd902707e6403c217857708ee35aa5b7c043191a425c2f982d7086e11448078c950f2e12cc80587ed08f6409a334c0d700e60b5c5b78c911942014c62f80230cd1317e0dd81c101560bac61fc457084d19a62f98b7101220b5c0d981bb0086010484b8c8d18a219a464a8451015e09d43d687570eb6402c3cd902707e6)))) (q (q (ReplayFast.packedGroup 6 0xd8c1784bcb8c7640ea150c1b71ee61dbc1508786973716045cd415182aa05425e4cf930ea1031e1d381ea818b031c0624b7d816e0e9c5be4bc7839e1d125e0c005124504be7bc8083172d048e091812f00412eee3cf8b84971b18845c64b898ab618c45c4493f8036032a080c47b0201235e49f814d11ad03160628020976f243c577814713a52ed62ad855f131d0c1e35b83a720c50a86150830703c92ec615d82bf142d2eae3108682975340fc7b1803f12452e96310868a97433ffc6c58ea301b637a25cec0ed1b152e6e05b81ea972f3fcc7bc806701990f067ba83c087db010c1f64b95802e05aa5c9c3e708b52e3e05c857f03d5077e1f38519098d04ce09981de971b090c03e82649713025c5c2c47720a91e4631887909703025c07f4b7f8e162a7a5bec57b03d52dee05b8b79828a07925bbc70b164119b61ca866c96e3157c83a4791812e0a123b6c7910ed90c96164832496df08b41334b1d84da0a2a4a9c6530caa170a1abc3a706ad240e028909483bb00b40ee488b806a3d9a124c5f31e9101c603882489033014c81347f5870a1fd23f9c20d20f51f662bd90808f2b0e0c7fa4025804a240a39ac39320811c6e0198efc837301544a9410583720412320c3870c81114e1c584528e2f00d471646a180ba3ce2253c033094d139630584e483a301840e8466d8ad23eea32dc4e11dd112f602d84bc8c870ec43f145e783761e521f2c39103b50a762f283e4844f179c14e40498092089a0acc3b102b119062ae907e8c0f161428b859c8be3155c08b838b0391176e12186b88baf158c243859886fb0df415f83c0888f157422345a9872e16a2123c2470caa3eb22a3cf4b03d1150e0f58309020114f62bd814703d114ae7ca83c4894b0ecc77344a3885e155429544a1855a0ac4041901488a7157c0e54447812a072a1ffc6490d0d0f96020828704690bae22384530a910b9e01585cb0be60b9c03a87270e4a3ef4805903109f24272173c5f30056172c283850118b640c2124c6131f92161c1248ff285af01443f9429f9f7a3f9c39a429d808e3b920e0c0350bb240c20d9c061020e06740b540bf8c46018e30586568097090411e40238366018c0118b93170a012c0738b768047012c05f81b300c62e5406b82d706e206ec1b38451053a0aac0e08b8f07aa2f3c1fe8023007e01045c68b7916fe02bc25082751ecd0706031829f00960d9c14e907d05ce02fc06b83ef07ca06fc0e0909900410a7e025837106ce0a7415581b300c602fc5ca825321450a76173804b017e06cc03182d7053e0bac3408607049e36741298b8901ae104c5c68b7f043e2ddc5ca8b85037e07045ce829d2152215c2528021007e2de2175c29f043e0b9c0d9806300962ddc05f8b95170a035c5cb82eb173a0a7433585ef07fe2e3c1ea8bcf07fa00fc5c68d5516f10ffe0df81c107de11ac42b802107cb010c21442eb853e0b5c30690a6853f0b9c0d9806300962ddc05f8b95170a0b5c5c0829900aa0bac5c78f390ec61e8c14f8927173a2e9433e901085d72e045c283fd16fa2e345ce82eb080e2e5a175c5cb07c50b9e06b82d7000a0baa025c0d705ae3ec400282eb0366018c7d8806b171e02fc5ca806716f601a45c085ff0a7a150c275804b170a2e4c77c8feb0f8e2e743d28ba50e2e18243af82fd1fca1b4c5d042dd869a097a0fbc34d1031018e031807b037a40dc031807b0bae0b5c5b7903908ae0b740e081bb015209d421b82eb0cb6052c32140638bae0b5c032806300be035c251903916de115c3eb81c1037602a413a9039086e0b5c5b782dd0a8e052e2ec82e6817f052c20680be829702fc1ea81b305ae06ec06b8b85080a102c1ff8b93172e2e3433b85cb02962f3c011803f00822de45bf81f7174217841f287dd1f9a185c5ce85f10c46407c3468ba487cb3ef47f39003045610dc5cd414b87fe2e342058b97170a10145c98677170217d44d187ed16ee1f6c035865f0296182c5d48fc90526137c11e805916f5052e03590ac817f052c05f8419083e175c1f28c9b19ae33a42ed8fb101ce2f922edc06300be31e43c68be48baf001401b807a87cb0f9416b81bb03822c7406b43e581ae06ec0e080a9015609d421b82dd07ca018c02f87d70b9a0b9c2a3ccbf198631ac3c68bdc87cb06ec0e080ab086e02a413a83e50b960b9c7d8864287cb3ec432d436d80ba1f62173c03517690b766288c8d006a0b9a0bbc05d053d02fe0a581b305ae06ec0e080d7171e2e5c05f842702ee010c22b80b1050e098a05fc5f30366035c5c28411017e2e320fbc4a705ba0f9205fc5cb05ae11440dd82eb015e010413a8b7f04563f9c3ee80be82ef2e5c5c785f3043e0b5c0df81bb0382109c5c983d30bc6010c22b802107da02c40258069096e09d41438b7716f22dfc231803118ad052e31081b30846105c5c68b8f170a107416b85db02962e040fb86230c0205dc12c8b7f006a0db43ab879704561904716436d8bfe017432f902d047905de16b86230846035c2ed825f050e18fa0a5c1b30846105c5c6841d17262e3c5c280d705ae176c127825317121a840a5868d06da2e7433684610d3a146428684b912663ba45bc817716f50db63468623203e2e245c2835f06ce0f1433c83bd1115052e5c48b7f006a17641ba8547037e0d7c29e836d0a860bcc5d085d70eb6) (q (ReplayFast.packedGroup 6 0xe0c0e441ed875607b262dc6a909b931061a08cee974315ec62d4b8d8aba3102043c08717410d161a28b8c85cf014c1734bb58402347239bc3a30e6d1fce1c883ea8c0f15445da44e58ac2181a1b8c3830fe501be03784e486bf0dc4011862906be0a32040c05d0101386e2fa8f649a4f019c7224c95806a3c02250cc95094129761d28fb289ab0eac26a42d3874a29720dfc1bf05a5047e1d183ab14cd044608f81108ae715cc2ba856f140934761ce853c818f02dc06340d981b6037c06c80e71a39345607c80f31a29345e30985c281ab035468b8d2701d635ba65bce1b1e2d0fb622b83ec896332dc2588d2701f237c25cacb951c3603e46974e1b972a386a6adc38703910bce1b1835905e5353604b8738802f005c00480ac892b087424a4d4981120dda099c3950265048e0918f62892b08841454111892a044268dc3ad075e12724bfc6ab12fd346668d8d5901e6358a4a8c951173b356c80280f101f634624a8cd49173916e62d585b88bc702544a842cb8b5e16f43224111859604422d8c5a70b6112c665b80df01ce3532255c4b109550fb62f183ec9a2f037c06c8d169ef31d2c0f44cb79bd232dc7514f33812e024c4aa4d65833a3fca6a4cd491b2203ac6a64d4981e603e468b4b9d9d462e746a44b9581be039c6b245b38b66169c34e47f7801e2e5239cc63107121fda39bc57b029a07b2187c1970e6e1ce43c08741061e0d4c62a4efd8d321fe2610c147190214f2188c205138d0aae1bb831105551f663ec8501028e30825dbc39120a1075e0eb8bb697c70e8c5f14e298bd21a7a694cd291dfa2b0a694c6971a51385e03a901b2011385670a86d50dc238a270ace150da6385a18bcf33062e170a547c06702cd28062f2823491af3de454741d79402235a093c0a1024e075a6add0051a3a03bc6ad4f878d36046c69e40d59b16352406a8de89f0b00dc81d4f7d800e00140654f79802e00440644317862e006c0644cdb8746336a7a1c57d01763d0a0e6c3830ab207324acc1b5036e256211bc145046d3dde0538aa68a8702dc2a14b9b87522e6a694c695157106560ca81e899bb34a43468cdc9eeb3f7479c4295852a0c32347c60f0d1d3dbe7b78be097c71d3c3c28be29edf1d3c3c286ab17c53d9e1d183ab15f13d2e13583810e593d261c886fa97c70b1c1968be29e8719442374f39870a1bc2387c5b30e1d029611780a497bb2f745c747f987061fe46724f338032004c0644eff865a0c3a77ec69916a93bb67da87949dd30b1c3a340a5814a0a22198cee906622a7a774c337065e2b42773c24307663eb2615c6ab18550b4e37482d306ed3b9600b800901553a4600b80aa9c5b087410f826088df10bc23b846e8ff3046c3fc4e1f871e40026b8c3b116d30e3c1e44b6796d22d9a6b5c4851749355605c87d89a531a343594d0b8aba2e12302c6050b850cc61988a9697bf0eac2c083af04860d04685875310020f141ad835d06462f7c1564d0b86820eac2c08bbf03d202d40a08cfb99f61292683c6490c521a0a11bc3a30f023dcc18681e5046e02d41554cfb86d6176a63ecc7d0e85053e01f814e99eb0d041e54cef84860ec47b74ced8dea2b12674c5e11f9d0c6e18d82aa99cb0e0c2ac811b039133762d3869e99b705342bd830f208a07a266bc5dd0d3d1fe67da82e28e431fe439087948ff7157c1c587fb08a5334600c800b015533266618c2b15f1330e35586ad16bd32fe5898640996f03846a44caf8c42099a3d0d03700d6017c21342b185621e841564ca7801e00140564bc1803600340544bbf87562efa139c2731782032a651c38d1f510f1e19e83c699430e348174c9f875e3e7a157c2ad055e09cc7bb4a01829205145004c9b8a1a124464bc3e71f953256110821f0559324602f90368d730a9435c4c73892214342b383e70981058605c847b179230220afc16102be0082604c3a3171d2dde5bb8c7281b7036c60480d501c236aa5bbc6f516ed32363468fab0d3932263568f88898b124428684c499031d3c63ec73b032d31e617885e905e931961d480bb0ca215f423b842f0e452ec65d88c6514d931ce5f28b1e98bb09ac62e4b8188ee2e02617c57b09f630ba637c57d1ef906563a7873b032931ae40086f298c331844a34c6585760adc5194c63815e365a5e3cbc705092a3e0338164951b2a3c54642a3875202ec1514c618dea252262fc3a107522be262ec64f060d316e356848d09f2053426c47fb8e921fea62bc3a70752282a2a3c6ad091a15ec2a3419b9e86066a62ac559022e0722629c117095131462da85bb0cad3116006801f026d310604a81c6987f0e2c2234c2198421d3a5f9c38b1f092f5e5eb8bf3186f0d1c1e54c2f891a151a080c0b9020130ae3548aee98431cec0cc47fb8ff61bc2547c6f5151d30467f980671ef1303614d8ed4981334a46b880ed1c0d036e6948d1901b6356a601c0b71a4d2ff630186b297f31e0439f4bf397e61bd45904bf397ae2c7c1a38bf297eb00dc1444b6796ce1bf45b54bf397ae0f2c58f4beb87623db25f4c4fb1f0d2f963808b6a97c7051418741338ad204ca5f0c5811fed2f5e3808bd697bf1a9c32486f28a4f11ec5c780b917910a86150852703d52f76589844697b311ec07f4bd78e162daa5e9c63b05152f460d38ff28a5f056c1fc84ee88bf14bc29f845e979f) (ReplayFast.packedGroup 6 0x1c6467f406384b6093412b805b193a100c1ea80330cbe32d463d86eb06e615141ba853b06d214cc10e860b055a33fc20485f9053608ec03183030d1e340a031ccff198e33cc64e85330a8217942f48cfd1a02130424f86670d0a2a0a02cc6eb00b23bec18086470bda08e41fb8cfe80b700cc805865f04ae0934375836906de05dc03187dd1f7a0614190805b0bea1ff40d981910dd214ec2a08c15179a307402f823318520b1460c84eb00ba1aec323860918490b16375854506ea14ec299821d07aa183c34785c50bca17a460b8c23184e0f7c2048c1a8467307429d85410d4e0c0c71184ed0476306414d8e6d184906ce0d98c15046630a4181875f081a3062119c40d183201743508b310c8e0a4c2668719184906ce2fa86eb0323016477d82fb047a191c65c8cbd0526173a02dc24d06de0da412b8185064200cc0bb900b06e61ba429d8c0f04663f3c638805b097a0fcc64384cd0d761824156876517aa3fcc0674185849a095c019817700c61f747de81850bda17d40d98fce830b093412b803302ee197c3748185058a1ff411f82fd034a064430784e70d750646805865f0c8e08fc17e823d052609bc37584cd07e606420d2c0330cbe191c8058257078632f45ed8cb90c1632b45988927099a32cc0d28d26878700cc32f86470bfa2fbc686860b19c601f480583bb96620be62668d26858b06141268257006605dc805823318e20fcc26682f917860b1217cc3730a760da4156876517aa30b43e580ce858b093412b8ef88467093412b8c69006605dc03187dd1f7a0b1467341b386de0da41268257058a0c8c1ea803b0dd61ba42998541043a17142e18c6d0bd208cc64284a717ee06cc0ce810709be3b8a162c3d50dd615141ba853b0a660874307840d0d1e171463b84090bca17a46368c7518fe0f7c64241858b1e0fec2c78001049a095c019817700c61f747de865f0dd60b1402e82f9030a0a6c0c8c5cf19bd061602e859b06c20da411d82fd0786195c1dd86cb0322061466a8c0109c206ca17cc3730dd20da414982ad0476182417e85c50d76330427085cb2062335424c82f909e23004670819d1fc50b1612682570b36163c000803302ee018c3ef87790fba3ef4375837306d231c402b8bd511e20a4c15686090b8a31b480184370cae0eec26582c501de09d42248bb291e331c432b805717aa033c29d83690f9703bc0978bb28d9701f4478458f849a095c2c7859b19ce01743668ce28caf30e402e8c2c8b3732b402e8c688b1f093412b858f081a166c3e5460b87aa096c37586e9043a182c32b85c308121794345459b881a166c0c68cbc8b37103418186e319f1163e1b78369049a095c19180330cbe166c11d858f18d1166e1268257006605dc37582930b36321c14d8d0d0c1619822cdc257081a06322c7c40d18ee14ec299807d081231d4616859b0b1e0644487418d8d9a1b2c65941778cbe319c6458ed918261b3465486e3193210342708c931e0209ba019c25704b61e5c0bb8c9d19161b6465285e90d9a32a43718c990832323c7df85cb093240c425c803317f505de3ed879704ae093412d836906de018c65a8c7b031a336402e81770d4e388c3e383030bfa0c8c6798c1f0ec606943d18b31099a06cc6038cb506c20da41e18c4307760614485417784b6093412b87db00c631ec3cb818d19b217fc02e8d03190608f43b187a3166213340bb8bc38c1232c20bbcc7b06e60da41568cff02ee2f9c02f80cd01062f0c0778c4299631ba435845a78b4e1ac2641c25b1a06093463d86eb05260a6c67f85cf8c1219822e2c6eb0dd208741e985eb0b850f7e2e7849f08760f7a0c6c25b0dd615141ba853b0a6608741ea8403198e0634681868f081a17142f285e919e633f4680849f07be10ec2048cea831b096c126825707aa32d437586e906d20dbc10e86a7064606342e185e90d8634021fbc2930cc1063663d830306e60da430582ad19fe0a6c1fb807d081a29844778cf309a6063460f81b3180d018e375854506ea14ec299821d19060f5403185eb0d1e32c2031c6eb1a1231a465585f51f9a1fb465c866300c534261ea86eb0a8a1ba41ba853b0a660874684868f0b86182c7e28fc98d9a333a7e2cfcd0d9a3432684c5e50bd234242fa86d9190934262e386d91a11320e3758c831f8a3f3c7e482931fa63f746368ce70fda18242654fdd9fba3cdc6604fdd8dd21a843b187a31662133479b86cd0f66333a7e9cfcf1e6e32aa7e4cfcf0dbe32ac7e487ec9f9f17cc2fa8c709f93198c32e4fc58dd61ba410e83d30bd6170c3048cb09df331a4673c6cd190d32c665886e30d9632f2658ccb1083232ca658c4190d9a33e2641cc83195a337c7e686e31982106466a4c8399061b7c65c4c839f9a320c36f8caa9907320c77c8cb10dc610646734cb1882a32c2673c41519cd320e63486e3083231da1b6c29b06d91d96805865f0ffa320c3b28c709f7701740254fb784fe40227dac6d11b993ece02a8299009717d40254fb18b020ea435b86510ea631aa18dc36b06353e5e08b8c7d18a93e5631d868698bb030c62e4f938b0a3e261d88ff29ecb05147fb832d19013c5e01585d12061385e13f8e16895f00ac2f984af0fd93c0617e875e966317fc811453f8a7e14c42604a43948618c45984e458b0640a268ec567098133be1c78fc48393))) (q (ReplayFast.packedGroup 6 0x45c3548d7c8c17146c29944f19fa22fa21b7c3df07c2003400d80ab0e0213c4308836f0e16182a308c701113211dc44f460b912e025441c436f8a6636442cb8595175a0dba302c2c50cc1180e2e580351ddd17f605b82b71bb517ee08b8b8c86e700941b98361051517e65e481ea8bef154c10887cc8bd702ec23745e982323d922efc74b0b250c6618c83ca8ba704540cb4543874e150a2e7cbcf07890c1e13580c3060d171e3568e7c8b8b0b1c19786ad19b516ce4038833028e208a2cdc46f0f621cfa2c7c2110b251516331848a8a831c0438588b68a6712bc279c4890b4113c6107883c89db0054006903900f51356217847709a913ae27580e901ea36c2275cd5f01de347a257c4eb095e22c2275c6fd095e22da273cf4d1e82118c71544df8b7616b41e184cb814e18fa25ec847016e216a25ac84d016e2182257c7070dea22ca253c1911ccd0c7e18f8f12893f005449f44418b0a0fee2b2859c87ef09741e543f584fe08aa1f9c52d1ec50fc61ef83e191521bd445643df8e121bfc45b43c38ac641da1c9c2c9072641321dec0b9177d0dd61db8ff286df2ebc7c640538b96014a1b6c5d31c2d0c7e79384d71ced0c4e18983f085f7013c17d423f8cbe402c6e2823e860b173430b42fb805205fc03a42c587223ea2118c5850b3906e60dc82311a9e037c6f9423181ea038c69741b99c12357406e8ea4832710f410c402f8ba200ba0c8c1911cc6134c760419189a2133c735418d8ba63eda0c2c5cd049105de29d85330b3d057644786f51125016e44e86f5113d015e02b846311a100be017819080a71f743ed87e11f7a402c19485f3005636a40c6909d1032403c2468577085e15543e1403380a6009c0c48074804b016c0128c93030a00ca02dc03300b6092c127821d02ee17a40ae418d809e05fc769415d82ba063407a8c470db230ca0c6cc8b0db232920c2c0f5187105de37586e907aa345a012c025006700cc02d824f1732092c36f8b8a804b016c12780250dd61ba40bb85ed0bf617dc6818cff0d66090c330417780b6093c1258025196a014c0bb85e90bd6340466386c30db600ac6818cf303721334270909d120a307a0bbc05b049e092c0128cb500a60fbc374853b0a8205dc663802b030a34043618d030372133484e87a50e5601d43e884e102fe307a0c2c02b00b6093c1258cb50dd61ba4714869d045a0bbc24c8c07031201d43938fbd1e2e0f8467e84370c8905de02d824f049632d437485c50c220614681402580b600942e28611031a1b6437186cd19f205dc689418d80b600942e286110496063465e40258be6016c12586d1004a322c6558cbb032608c41168f3700561f747de9003086e03ac06f8bb912462f6a012c6d100b6009417382c519ee0bec0bf8c270d9a344c27081b885f732940298675095d0b16029805b0dd217a40c982ef058a3b4c3938fbd0d3a126411c42c585ce06240bf8c0517e2196c3668c0a83271ba471440258da233340128171032606240bf8cc517fe305c25c8fe2804b1b446668c8f0be6014c01282c5213900963d287a30e561f8403a80250b8e009c5de8ccb17fe0ba6177829c858b133402d82c5182e3f243748611063e1aea162c4cd0dd212f40d98cce83731ba40d9c6110d61016e01981b90366016c3688ba280b70b1402d42398b9636a20dcc05b0dd206e402d81b304720ba407a8c4685d31b440d942c58dd206e211cc6e90da232940dcc2e91c5106ce02d825900662e640aecc9d01ea310a02dc05b0066099202dc61d043a177c11c81b30372016c37586e90b8a170c1628cc10056324c37483050d621acc270815d05f63352182cc7119c636b43b183291206335407c841d19a50b1616286c906e60da46548c870c4231441568d0d05360db4430864b10b50b1637486b10d661334270815d05fa0b1463b82fb8326208437a881c858b1fac59841b3836606e4019821d1732177c11c8b91058a2e0c2ff805d170e0dcc1b4836f0c36180c3008323174e0ab45cf85fd06060a6c3b18a6500c6299c3d184cd0c960fd2162c23917222e0c3648ba70bfe017437486b10e521aca11cc6eb0dd20f543024233820e06840b541778bd61ba40bb418d8d7e063465d84b50b6506e60198265037232b410e85df0c3a322c63486eb06e61ba41b485c304660ab465c829b06da218432590888467188462841b98dd61ba410e83d5036632d42ef8604836700cc30a8264834b17d402887db0fc2197c80583290ebe0fcc0a48ed28323110480741858d861b3c6808cf302ef12d434e405b8066099430e805a80c729843548a6680b708741b78369064200cc13285df00b61bac37485c50b86099403183d506de0da41908361083a18840bb83c5030a319c6078c87077a0c1443a41858a7615041ea84f3030a0c0c43f86a910ed06166548c2919e20c0433c887882ef31a460a8cad0f8e32f2031c3d506de0da41908177171631a460a8cb3195a018c65541778a7615041ea84f302ee303c6388c77190e133c182887682ef0f5429d854109e605dc6148c1d1c4630620bbc3d5060221fc43b86a9174e338c6678cf900c700ac5ba405b8dd22ff202ccad50dea2b5a019c25b00b600cc66c840d00c500ce02d825b0066197c12b8cb5049a31ec64e8059183e402c02e85ff0d421d7c598864703720a4c17e81a5099a) (q (ReplayFast.packedGroup 6 0x87c10e82dc805b00b41c8800b003202a41c685af0b8201e41fb869f03ee36643688d9483ef03cc76186d11d8d01e61c8800b003202a41c68079037638b42e0821d1b2e3acc749827d19ae213c16d8ed083770e441c6800b003a08741a690331b2e38fc13e861080f316f42d7863f090a0b2a016c5bd0b5e3aa431f82cb090a0e440058019015225441c685af0b820f2c12e8ea70d3e1b44756400380463e6c1c8800b003202a41c6821f003a08743058211000613ac6d88edd1dea03c478d84151e1e17641fb8f290bea38b41a690330b5a392c0dd84b480073e6c1c8800b003202a42de85af0c7e0b2c0fb80f1090a2e7400180791e19000e16584370b7a16bc31f866307ee087400185d9005a087c7798f190bea3bba0fbc4851f360e446d583cb0b2220d410481f68423008c7cd838d0722182c0058019015216f42d780ef01f61b2c31f82cb0cc610dc2428087173a084433d8dbf0b9e0a4c10f8da30bea087400185cd0c063eec6db84031b75084607d821f01de368c11082ad0422370a365c0fb01de087c10e84eb1b3e36946e086cd0d96122c21b8421082a37246dc85f502960b0430146cd843e03bc6d28221055a372c108c29b10b2084441346cb8cfe37242d785c10d3e3ed2305c00b003202a42d785c10d3e06ec30586cb01de03ec6e68dc109121aea305c5bd0b5e004c00c863f0596158c2438f110c151b2e0dd85af0b821a7c0058019015236c479680f10d76186c78d80970126121c41741bb8b5e170434f800b003202a42de86630c7e06ec6d88f2d0c36024c41486bf8d2e20da0ddc5bd0b5e198c31f85c10d3e03bc160861b1b9901ee0058013003206ec054807a8d7721b434b88ae8d1f21ac34b88a6830f203c08d880482e7061c0b9817b030638ca0b9c1871a7605cc6a24187830e063c0be8d328d0f045441846798b0a004c00c84331fe60edc066465b8ce2196c409467184260824415465b841e201232bc0b917b1191608b8119105108062bd8147040118f610281fd105518d62aa84d48c67120c2d0461d911a1c0445a461b909e1a5c4294615901e1a5c40d4611909e202c08a88248c0b2194385886e8b9f004c00c80cc81a30adc06845c38aea16042bf8b4c84fb16ec749827d1d5116ee14182811d1d16d64378699114116ce34a88688b5b2014049880a8b530b1c77f447588ea405a06dc2431e69036606d80d91a2a34b40758d748b37025c04a89668157003c00280aa8a8f31f45f94541829a0cbc35683a31efd14ee27c854689af1b942ab873288db166c2234443876e135a1edc42f08ee1cc43cf871f01fa110c236807307b60fbc21445338a662bea26ac1b709a914ce37a8afc89db0e442b2843109da3d8a285c09101f913b67c984bd0c85130625484c10a79139e283833b1f2d137e0ff8b9a89af16143f1800d1fe50806100839d03d332040f444cb828e30ba260c7bb0e9d12f6041803f001912d6018861712721f7408c8f2287ab05d41ea44b383fa30fa257c5751ef2164a006c00d1e79048e006812282bf00340af4151801a0542062c00d0189128600684a0893f00342d4446b801a18d222ec00d12a50fc600686328263003409843e1801a40d21efc00d0b850086006802087b30e342e743d78bfe01743f384b306090f56014804f00e90a7e083819d00720a7a1e6c3cd07aa28743158a2487ab18c43168aa8879b2aac513862f158d0f0e2f9830485e319bc2e8803504fe42120f1c1e305e22a1c3258a8a85e319443278b6283c72d2c53c864d168d0576248850b098102c608b81c680b70dac1ae82f0801300241e6401f89ae3af2006c00d02b9006e1d78fac801b00341f84015875614f2006c0150ac6159400d800d015616b42998597016216ec1e5801f071e168c14682890c7a0964344401f816216ec2d686450d0e12ba00ac4af0912016c299851b0b3e160c78883c3003e00540f183d7100e07fc41141e381620f5475d8def08ca3afa00fcf11093d005600f801502ce02c40f1846308c2377c1ec8df883c7007c00a816703c637746f883d98b660f5e10481fd1011078e00f801502ce02c42358e7f1d8a16cc0f1820910110f0e2dd85ad07860f5c265863c87af0e447d483df078602c4299801507ae0f6400d80cd0c860f84459889b10b612f43288bed0b2a137c710847711290f8600d8015019a190c1f08861113e12d4327845c87c3005400d80cd0c86139c1f0845d017602e4420445d8a6602c41eb83d917da16543388e2087c31bdc44e43df878606ec00a801b07c20b14066864308ba0f7c273c64d0c96215a1efc5330162341437b8f8d113a16541ef445d8036005406680b11136216c25e906087c30e441e188b31f52218405880150036227c066864f017638aa1efc0b107aa139c325865110b50f0e0dd83c31f1a14cc2ca80b107a7188434443c38c4a003400d83690a762da42cf8487015902c62dd85b5016218140ae436f876a3fca0aec54102b902c61ef83e10162314424383c30c760f4c1eb856317821172058c36f01620f7c1f085330b2e16542768f8d06d216fe1b083c881630dbc2dd85b50b7e0dbc2dd85ad001a006c058864518a20f2c345825d12a1182e06580868b7f40f4330436f87be0f8429985b5001a16fc00d836f110220b405580951126182c40a85150a1e221462288870d62) (ReplayFast.packedGroup 6 0xf9c227844b0f9e3ff211fceaf01d6366c11f844f010108fe01382271de208fc76b427b9cd612f46fe423f896e07ba10cc1931d3907be36b8ecc804f009c75740378dba3b3a013c0370832009a0e0c0cd03de3522018cecd04ae1642013c027006e00c474b825703823b3a01bcd530102009c76784110b3100c610c8dfd004e3b3c7218031006e09ec01e823f0fba3f9c79787ad1b3609d4021c04308ae248a11fcd5300523a74767823f1d820f0c075866b1b363b540418e00847f00a474e8ecf047e184c15486230cc109ee6a980291d3a3b3c01882250cde06343ad8fe706521f7418283d50bde39ac76a909f18b100de767827b1fce1f742e684151d92092401b427b9e5e1eb40c68d9b04ea00f422b84488433009c76782191d2e173406f8d53080610547608ec900ae1ad4124423f9daa17bc33583048433037c6a9824d01be354c0138ecf1d3a1ff43b187a308063b0402b84151d9107062c88ecc804f08640138dfd01ce3aba0d8ceaf01f20862013c027082e3b32013c4011d82070474b825b1aa6093c74e8e430316009c27a8b7504f639ac266805100ea1c9412c81b11a4d07060e0821988263b220e0c1931d3a3abc07c82551aa5064e0148eae806f100c7604029806e354c0148ec10326100c75c4193832608647644193838237f401b8d5300523b0420781931d9e366c2fa86771e0d086601b8d530052102476041c180523b0401b8d5301ce10247644037806e0704767403784323ae42ec805100523b042fa82f1006e0f8c07c803d05263b545e28ec8843300a476083fd010107060148ec1080e020607c8ec8806f17d416b865f0b7500a604080291aa600dc2108ec8805303e476480290102104c75c85d903821d5c3cb818d20121c5c01e8275086e16b20e0c5ff00ba197c323823d1daa0a4c33f865c81033b3c0e08d5301d602020e0cecf0b9a420c2ff8c49189a00dc764823f1e5e15ac3ab875b0cbe402c3cd87fd0eb22cc420a85771d7208640e0843f087211d42468788847f3b3c040cd9b0b9a17fc02e8c49189a16d46a980290b76197c3e482d71bfa0a4c04180cd00ce39ac11f808100e916ee01485cd0eae1f6c80482c10c2d16d62e685ff1b9e106e32f8e8b0ffa37f201bc5ff0f1a37f401b8ecf0b9a09242d987db1d16366a01bc78d1bfa03cc6cd80371d161d5c3cb8c9508363ae22d9c6770ad516b634081d48b331b7476645918dc63ad229dc5150912166225ac57918b50b7623c82dc841b0e8c10640b18ab202c218dc36306350ae615c8c5c861715d4185434f8bba0d3a0f6c58103d90aae1d982aa892315e452e4123872a048a1ffc3a31edd0fde1998c8886cf0e243c84357875231ba185c20706ad0c0e1d68bb685b30adc16c4301901a07fc7a4883e85d718f4165884485bb0adc05d85f685b70e0c22342d982ba02dc5e440db867e036a165c7010e1622d2140c50f0b41088e2dd8d8704fe362a106c14d0a75061e28082008193024c0e2402d805a061c40b402d8c8a1a1c4344003986e000a00cc6f510f5000e00183ad005a006443e402d805a006637a8018805b00b400183af10aa0adc42f402d805a000c1d683b100f316dc2d785c10d661a7c798821f1dee004c00e830b060639e4784834d02c9006600183b11092000c1d783ad0762087c009821d00320834438885510fa217c1118079069a032405b82b71bfe380c70283011bb60b640ce8dd48447000c1d78855075a21f41d88013003a059440f814510be004c00c80c90bf9083600183af10ba401c00e8003075a004c1d88165075e006406483990b6e1704359820d10a2204415b80b703fe37a2106c21f016e083415b884f101607fc7b7420d9c0638441858dda837719440618f7082bb15d410380c681a71d1c7c0402d8d26000c1d783ad07620e6430d81f701a60b2c01688b510de212443d885d0dce0b1c0db8f4b0f061bfc2a0868f02ba228a016c697005905762b3836906ce12440ae858305d5034e2e083ad0b6e1acc06986bb037618b411141bb8dfa22d2069c3b1075a0ebc1cc80d283071a5c42140d381a607dc2b385610d1e0a042e085b70d660832069c1f70d2616f42db8013003206ec24283e7030614fc33080d30a32145434286150d1e108c10a84b0837706ec244868f0e120a0637f88b4837717042db86b3037608361068631044700f4108c69710e21aac431420d8d2e219a0ddc8b510de212443d885d0dce0e040db8581058e1aac135878f10060ffc3794183890a2e4a054c6f5115501ee355887a800716fc2d785c10006060c1e5828100f60e341c890070d3e002c10e80190152084430a86ed043a21bc41b811504120832054c0a9037501ee110822300f60dda140c28110a50a0e1048e4085031bd442a4211801600740d48134837706ec14182811dbd06ee6d0827f1b65060e00183c907960e441c685af001600742e08079068240cc34f821d0376084430881831d5a09fc74a4183843a0b6c0c18d5685b709fc6b08183830609f640d86f5103d08467208e4d01ea34f20ddc013003a087430d86150dda21bc41b8699022a228410681bb03f6229c4248f6b02d63e4a106ce3704fe38d20fbc5b50d2e16ca0ddc615041a1afa016c6f510e1000e0118f9b000600b41c8800b003202a42de85af043e087412f826303762544340863e80f3))))) (q (q (q (ReplayFast.packedGroup 6 0x12c10887fa80971bd441d40418d5a1aac452403d8d5a0002016c2cb0b5e002c1108013003a170410e803d000600ec1c782750516334422c843708ae01041a68341068e04d434f802d098e132426285150a6e05ac7c48658805b16bc2e0869f0016007409a821d005a07dc723814b1ca1010616583cb007b19c401e907305d6204c43988890082087c10e825f0b0a223441585af0b821394441869d0d2a012c30282f31aca0bda025c00b003a0b54197811b027a393a020d073111219c440982eb111a20ac2d7800b003a17041a588650d3e1a5c020825d09ca220c09e8f87023603d47264041843e087413181a30cf100f631e9073108a22247fd865a8077088410e8f1d000500de38480a88067158429d40318d560002017c8b50b6e1704359807b000100a6014861c8057121c2cf402985961bd444840278682067a006c6890c461a2a000ceaf0002354c04080291d3a00046a980271d7200ac01880df1bfa01a40068ecf0fba3ef480184371fce087c6258c4f006600bc1fa8d9b1d2e020c81b8041019a0edc062903b015a0a941cb8377021a04241f98ff2806711c40148e9d0002354c0138eb9005600c406f8dfd00d2003476787dd1f7a400c11c87db2016087c2e58c49189a00f4019867d1daa17bc01b8ec1080a3b3438d8e4301d6366c81b84bd00e100ce01e847100523a740008d53004e3ae4015803101be37f4034800d1d9e1f747de9003086e08e43ed900b043e172c6248c4d00663b542f780371d821014766871b1c8603ac2458d9b010640dc01f8443019900de2aa8819213a11a4233848d01d63962019c60d05523672018c00d1d9e19d40188ecd001a3b3c0138eb90002354c2e586170be63b0420280808063003476780271d723f3476a80291d3a00046a98031007a1b8c75a8033009a013c6fe8e6b062a3162019c00d1d9e1b8c75a80291d3a00046a980271d7200cc1258e96806700ac13f836d0a0e222a018c00d004e000427a842d085219f405f40298002354c0068ecf01f23b240148ec1080a1662014c0011aa6003476785f5004e3ae46248c4d07de0b9c21480290fb60694029865f201639ac75a87fd213a069c17c8dfc8053003476785f5004e3cdc75c4001801a3b3c75780331d3a00a474b80011d92107c0184001800200f475780331d3a00a474b803b043a003476785f5004e3ae433b87e900a2268c6cd8ec11bfa020c14e828700ca112448b8459024500060068ecf00663a742fa8eaf004e3ae42e5866f0c2e3ecc3ee87db1bfa3ef402f802f1b363a2c0418ec108123b2476d80011c32012a019c00d1d9e00cc2f98ec1081a3b34006803680673abc0068ecf0cea01d40138eb9001a3b3c2e586171dde1f6c21b900b00fe3b2421d87e9007a366c019840d1d82015c6fe8f0708920a1c74b4033804e3ae40068ecf00ea172c30b807f1d921fa46cd87dd1f7a3abc76686d71dae00cc74b8f0701ce37f203fc0271d72003476785cb0fba3ef481884990fb6402c20f84091d9a3b0436b871b1dd63b5c7218e6b033a0a7c083875d1d2d01d60138eb9006a093474b4051801a3b3c2fa80271d72172c12486770fb61fa420d8d9a808f172c1eb400d801a354c02381851d3901163c185a8801b011c74e82d7001a096475a400d808e3a7402880271d7200ac6248c4d031a3a5c00687610ec63ef419487a3120601d47668171031205fc7218e6b020e102c74c8ec11dae2cc43ac85d50aee403c6d4842f0aaa126c278400d808e3a7402880271d7200ac00687970f3a402c395890300ea3b340b8817f020a39ac20583bb1d8100360c68e97008e3a7402880271d7200ac0068ec108163b342038a1f1d923b5c01985a50ba208f403f803c8067009c75c900f0e3610ec21e8e43007a0ba46cd400d831a3a5c0238e9d00a2009c75c802b1896313c35286a10ebe39ac14982fd001a1e943958903006601d47668e4302e201140838e991dae17546d4849902760b9417680c1020b08fc6fe40c180ce070446b400d808e3a743af82ff0d420a4c352818d1d2e2cc43ac800d007a35ec76a908b1d5d00362bb8051004e3ae4015821b189231342e88f17201e12342aa842f001a1e2c393871d1206136203fc293008e3a746bd8c0d1d5d003621785771cd608740138eb9079e3124626848d07ba15543c5871d09b21c6c7218105008a138c03f80c1001a37f2082c48f020a128a0c6c219008f064c721824f1d2e09546a982531d6a3abc10f80eb1b3606c43938fe7031a011a0d8c0df05f609ea0c6c0271d72093c74b8eaf04aa354c0758d9b00560634115803d04ea11442d64193804e3ae412a8d5304a63ad41278e970cd21d6c19480331d82101c023cec903ba354a013c0471aa6009c767819304aa3a720c9c0271d9e011c6a9818584b60b5a013c1ef1d2e011c6a984151d92106476681b11d8217cc01381850fb6402c77580571cd637f40c98e9d043e12f475785b31b3506160f78e97008e354c20a8ec903623b040c28eae83df011c6a9802703de3b5c25f822720f20bbc053807d027107be0238d53083207ba0d8c0470806354a023c04703623b3a11fc0df1d5d011e0138047044e3b5c11f841103dd011e023823f9d92077607c8eae808f009c208844f089a3b346cd803d047e3a5c0ee81710302011c73542d783263a5a023c107008e) (q (ReplayFast.packedGroup 6 0x4b464d408f8dfe2d6a00ec08f013e0072173c0b7017229da172cef108510b5e1168f6885a729fc05c89c08217042c55086951539023e047801c85970e7c1d482d2814311e4165408f87c2023a04dc09b01410b46281850912790b2e23e8b2e82b709b4144407782b601da156c03b06e50a560e38294853f1c243888a0c852b081c143c6ff0e1228420e3cd71008f162402b40378626086401b82ac806b00d402341b189060f9c28a84248143028400e41978232065a013c1b1200e009a0d8c1c7004e401c0d8428596361aac567427f8766417a13ecb630d562bc213dc2c7065e3bf210dc21b149109563cc8b8884a70e0c0e5423183fa08c211fc0ab206d08f628d807883631c2c0d841db83b61dac097c359025d049e1cb8126844f0d343f940a381463f1a10dc6ab145507764bf89a0838b031c58981f2833f2a2c3558062830b0614502413d96721aac56c4027833e086c01381dd16ca04f43808b18827b250409e8b61047a2a245b28487044e0b140a5899f14062d241de874d0e8208fc52383870126071408a8bdf157e2bcc0b4826f068e0514355824f866639f211ec13d16c2121c15b824e827b089c16182c1057a2c645238a890d460d0409e41dd8436071c0cf821b1282089c11e802703ba121c0a58b6514062d241d58581077a1d4c40083d30c921bcc3558bdf15e5077610d81dc844f084c1138b18847b086c5448027033e08f45018b6504a6121c5a48019049f093c5234253843608f45448027033e2d845a480cf0cba120c22a423d833e009c10d814b03bb2d8437e8b64804f086c01381c796321c045b2402784362cdc4a0819f044e07740138a03047a267c04a855d038e2a245b28253148e41d439f8f7317be2f8457942538756089c3518b4917ba0e0c1a38abe849b125c5c241c7874e02dc15b8a47071e4004579814503ca1d343a081c70f2a044c55f8249868e08b41ec423d833e086c4a0822707220f241d6813c804f067c10d8941044e2cdc2c2800307623e4c608899f07960f2404a838d071e2afc0578115004e35da0eec21b166e08f4501824915122d94162899f012a2d2423b80b903b909265b28b9b0ea21c7c7a18b48847b086c59b819f0006267c04a8d71015e362a09ec13d16c9089e10481ff133e000c5014075817201d41a8852684371c2c00342198dd20b42068c6ab15c5001e00386f51285001e0cf80d10362089c1c58209000e08640a58487049e086c11e8b710e7e1d0c7b9877d04921bd47858b4b158209345c781150672415a127c63b1749093637a8697158108fe1c7863b0d4609b43458259051508f637a8a4883130d04800808986b6176a003c089033e089c0038209187e1cfc3a28f730f3e062410d8249049a3dcc70f82488313082461f87450f3e02541d785851f2605045b48fa9079602bc1c6832b031204546bb8547027213d47bd418995622e245104007800e022637a8b38800f082461f873f1ee61ec40038089047e062411e4089987e1d140e78211011106261048e1f0311022637a8a8a80eb15fc2364007841230fc39f87b1012a06f42c283b10c863e4c5b480af175e2e5c00380890fee01d410b8d77022a2ac45608f4314a9093612683bd17122922126cbdf169509261248be1077a2b8a124caf518122d2a0c4c18915ea2a2c1d18b7a847f26ec5028f4313e508f650a84df149108c62bf80b908d908ae2ab869b1e71089e37a89a0844309ac15b828484230adc135836683831cbc22940d1833e07040d88219058a033c10880a704361bd40ff8a8b01a22922108c21b03fe1bd41088b391696087e23b821d891237c210dc6f51409086638386f516c5084605b80b914f107de5df81ef861203f20eecbc9177d07060cf800303631bd458d41af987a3b1c25581f080970e5402541a78abe1e52099c09102650696577826f198600020d1c34716dd04f609e8af2833f067c5af86f516b9067e384819d8dfe2d920c9c145095d06360c18dda8313137c5f08a60830b1aac4e8404b8aca10c47b1803f076a012c04187e283071d343a7872d0f0a0a520afc42f0d6e030c3288fe082a32f8c7fb414b8ac6121c788413d84de00c209bc61f0d1504c632783a720cd048e08a83391f15028e04e80a3003904260fd853c820f0eb41e341058b0641ba015c583005503362b18230817f0bf405f40c584de0002060c26f007902fe13786af000102b60d78c5481531efc3dc40818a2a167203fc4890c7101ee3aa8b8e80f3158c7eb4075871a4082038c071017602dc4fb407194fa02e44df405796ee1c545bb87090dfe2c9a029c79517f216a2028c03f1d2204da025c58500963fca027c26b056e3192026c2b704d62e243b683668007000c276404b8006057a020c00302a100ee001846a806f000c22e402f80060fc2016c003026100a6001849e8043000c1ef401d8006008200cc651060d004e2c2906e800700b400180288017159483540038b6e002c00e85c100060f2c1a68341068e1acc7a4903d0032004c0178001006e3e3c09d8f6b0081004e009801d02ca17042d785bd0b6e0c5c34f821f060200ec03c804f04fa012c0a2804c809f378414c8e70809b1bd4424404b83fe212a01dc03b0c29006600c887c807707fc0c18848805b00b40148003071e1254314803b012216dc2e0900107960d1c01786b30002) (ReplayFast.packedGroup 6 0x8c13683af071e009410c823f05620aac32a82ac81330e546b88099039e106c37a81be839f35c446e81bf11960784259873f1ee60b0a0dfc9350afe232447e80c70e9a1d0416d8b8d120e044c12440998006026420d80cf02be11dc05c821c8133000c06782e9043e24da00cc3950032105c476401987ea31841f48019058a10040578099037e104c20d8643016a1bd41e586410e8a1e7c1c3855d126a15f42368b850c9218a411182590d0506fe00c82c50756104c1c3821702bf1bd449a409987ea318400c82c50805006604c88e311e609ac15b8019118224b40af8771054624920afc74116e224aa00cc003124a234c00c892c81330264216841702be33d420981b50c821d140e784350dce0ea410888db17d606fa0afc58103c2057c2c08431086b1bd447e4431818e1d343a087690c820844464442d8132000c21688cd119e013c46a442d800602642c0842d02bf237c472847702bd10b637a842991fa013c49a40998852078404c8625126e0ba40488fc311da23fc23b857f07320adc2fc43fd917622f41fe88c88853109404cc8ed11fe232c4a783870c620262212c00311b9026613582b70131106e37a88da882f1bd447544138dea23220dfc8c9120e23f447581bf1225103e354894085bf23b44a7890911960b7c49e440b8d2a1bc21fac3f5118910262448ba48807253c46589370c823d745c443f58e160fd21fec04d11850fd6380894e86530fbc19488fe87e322fc48c811b12010fbe327864d126d0fa638283ef07fa0fa41fa81d507de1c1c4748631012e0fc446c84030aca0e445d48df7017224ca201c0af1b2e100604b809511750fd61fa83ef07fb1c1c49443f587e60fd4001903d11b2253447d8b9b0ea21c7c7a1893287eb0fcc1c783f50df623621fac3f307de231c61f873f1ee640f447d86b712650fce38383ee87e3000c63143ef929e1bf44a543e987d21c2c383891e87d3252c3898920860f0c1c3ca43c387861e521f1c149028e27321f0c3df12e204644c643df822a045c552419383260ed21b3c3670e7d0f0e08a833918f90ed637f83c286cf1efc5f44307822a31f20cec4cb0d7a13020c9c19d0a9e064c2c48057004e3d242b784ff042a11f42c987d30faa1e043a086ff06ce0c1c78583b4840705a4733419d832615cc1438709033a0f8427f82030a9e11cc2c983df0fa50db637f836c87c31bfc5a943df9ee635521e9c351088d0ed62238c3f06a20d4c1fb8afe860f30fc18343738d5a27621afc149028e1aa44ec41938dfe0f0c23e83bb008e08540c9835f0dfe00747a4859b0a9e0d9c32087450e821e7c3ea83d30a9e14942b884450c622d4a1afc01d06b5065e196819683270eec10a82870b12015c23e801d0a9e0d7c18186ff03260e7a1afc35b07960d0437f83b486b71bfc1b9433d936618c450642ef8caa0bba175c62b12b9056e101857506b500de19e8ca0804b09b40ad835f05d6009401b43dd8dfe0d9a1ebc7090dfe2a521eac62f1f710f4e2848592879f18c45b6430b8dfe00741858372878f051419981e88133190404c8bc6876f15c42c943b58aea0e7c1b38cbf1fed0e7e3848afe86e71c24529436d8e122b2a1b3c70913590d6e28285e882bf23940af88cc837f09ac0df8640869f025c2f142f98e122d4a14fc29f08690bde315862f13690bbe30c868885b30ce42e942c3926e23fc35b88dc853f189c1bb411f936e192c4e140a5814a047a091c383024502fe26680be85370074013429584da129206dc3b301b5091e1a381f0848b081c16c421783fa2f720e3c5530b1d06fe1c38ee883270e8c28481928347045c54e40d3870e06d416380d2824329443158a52823f047c53782c11425047e15e82b7146904463268b0c814b0b0c15d82bf1431008e011835b06bd026e03e862106cd0076023903d003900ee123826d049609140ad8b1d013606fc01d409f9c1203846ae40718e221bfc3848b6c803b047c023838f05ee071c0ac834d00fa144c06783c506c60d9405280710242044439a81a3013e0074503852e8243144c10b8c7319360f9c090801d07f214bc1a78428842f07c470a41c7823e011c17b838f20020a540e380cf073e30dc2d1865d014a0a7c038836d05de37a46fc8c9b0a1a0dcc14d8135042e379c00882f8873f029c08f436d88f212044a242ef85a20db42a682ef06e50bde31d8d6a823f011c1c783c9075a0ec41e58295069a0edc14382f70776142408f42ed8a120e7a08fc5750b260bb4177811f0fa605147b983b4823f0bbc08f84ae80e301c438182e887871c245a043bb8e121bfc4a743b78dfe02821daca5f077a299a1cfc6ff126d08661d6821885ef15442a786ff16810bb617b82ef05d90e5649586f512590b4637f82d086e71c243888a9086db1c243888b5686cf0d34132406780ce3f6a06bc02301ae0d6e3148c3486971a644fe43298c9623d218bc5ab1f550c5605c8e268627384c78180df1ac508be1178bf480b708b402d8f90860f2d0416d8aca860337ec75680df1aa10bfe80e828885f70fa405582fa85d30bfc05b82e885ff27ec05d89c285f73a440b2406980d2017c13242f9893a247427742f78aa2153c495400d8d12003433042f3817627c2178c0b701762352177c5750bbe0572176c8ff0df223f2175c28d0bca0a22174c0b9150104b67d78f38813f))) (q (ReplayFast.packedGroup 6 0x2a4a0eec04f03ba09147a741dd83ba085402742458e0e013a10ac3e50e0e085437a8b58842b02dc1c880d307a214ca0eec04f024b1c1c37a8b2480bf017c092404f809e0774103c70115290776027837b066e1c0450881cd85760e6c10283c116f906960a686af1bc5013e80381a5009e029c4f08a71146e02dc15b826b039a2c3a027c1a513c229c458181dd1faa28dc0278b0e83df0adc0f2c26b06ad07765818b150aaa135458741c98dfa277a0d2cb2707220f941e88a11152a2d6c0ad8afe82bb2bdc0adc0b701a504de00e8b4c825300745b34111803a2c2a050c11114de192c5344071823204544ce40478cce195a017c2d3017602dc4fc401d808e00bc1568071040e0074047c349079501c61b6802f80e2011c0178215039100be2c4802f00ad022605c81ef181100be017808f01120eec094802f05a2023c2a683dd19ca1d043ea82de8113022414d802702ba0ebc7e1815901410226017808f200e0eec04481299e920c0c143815b04890226017808f077604642c484cd0a3a13dc16a81a4805f162402b815d058a00bc023903d02b900be2c48057005e02241ee83bb05860b743a087d50aa614240f2408987ba009c0ac808902b902861ee808986b60a1c161855320ea1cfc7b98575017230240f3824502820f441a18088805f00bc1ee855305ba1d043ea83bb09fe0b7a017c6ff005e0f741ad856f014204a2017c15d05aa121428c83e7026e0bbc17c802f20f20d34151415d82ba011a0c9c1f303b905760ae81930393401c1dd415d839205741eb41c9814e07220aec1c9072240047a4835b050e091415b81b7074e0574163874d18623d2a16ec55320ea0dc418541c987ba0f5c0e4828707ba35c41ad82dd058507260ae874d0e820dc467283bb011e154c16a815d0e9a1d040e442f385e626e20b3c0b901ff03fc18481e680c301840b3434f8706085a094c4fd02510c2e47686f911d5068e1f882ab034507d635486ad15ad010602081f48557045408c898482a71b9434d8152823f0aac08f89be84ef044413b42cb859629cc1d08ad6843f05cc10f42798ab2314a09bc637026d094e0ff8d5483bf0f5c52b419382e2064a0d7cc3b035d00ee1cb803a839314641f381c904a6044c04882f903be178413c42f98a32077c64b84930d3d047e155811e85e302e458742ed8c5a2d02151c07d195d09e622f8fca83e71aa43568982838f1aa41b94121824228fa0e2c34f1e6626ba083c3ab07462452018c10704de243401889428267404c547412983e6071a017c5671a3a14fc22d8493005d027e5ca809f196d041e266826f20b2000200ec2d5003a328c023401d8776011c1c68107003a0f5c13c8287099a05a40a380cf016e376200ec027003a0f5c13c830b050d0076156820702660ab41eb83b5003a04a42ba83dd038a0d6a14bc2b70f9904ce09982ac848b1bfc1cf408f8e12023a099c20707ae0a5c00e824505e2154c2c5813306b5091600e858d06b60bb416e8133848a04cc1ee4297803a0b4417885510a9a0a8c522829716b50bc62ba80c71ee61f4c16fc1e505871bfc17c4085856e0212156c279050d0aae15586510c9e283a155c2ab13f50a5e1d48651052d0aae32689f6854715442a68b4283e71ed40f942a1812a024c50e427984f20db214cc69512e504de2428136852f0adc1358571017611e404287230eea14843d481e48223194408842858d520a1213ccbeb008d067e13582b7033d09de3278b1084b31ab457f419f8d5e0d5a031c26f0002018c356819e8437086c3568a2e84932ce43568ade8447180433041e588f20eda0c1c1b7028a060c0f28299052e419210fce3d1c62060469a40218c12008209ac1450b0207a2002c005026908461d586a9099501fe1c0826b00fd07363548356837f0e043bd82770e59069609c8e3c807b06940df826f007a2be20dfc26f185600020c6cff702a23d943a686c10ef6048a0c3c33b030d046e1a98cda81a72e84795873680ff194424840199ee60a82003c01918c20fd41ca807f000635c405780071ed6058c0c686f50dce100449a88c9122623ac49d855d074a10a47d4838d0272241c08d81cd01a635e43a28279177506360018d711ed623b416f8937129e01341c68fa911fd0096012894e80ff01fc10886f5043901fe003818d0aca01fa0c6c18d09d21bf4108818d800e160c28783fa800f0e5410c8007043e063410886f50432001c0df821f8b0a00ca0dfc21d031b063437a81be839f0bc447a80b9119d06fe0c68003058a073c5b483ad037d073e0c682c5085223aa0c6c007058a000c067866d004e1094174893711fe24240db83a7129e1b94026838511da2da41e583ad065605a448a814d058e063439b4007872a087c37a8223042235c40e784010772001c1fe81b5049224bc47b804d11cd09262ad86e5091a24dc21784770aee396431888ec84470ee400386f500060b14212893705d223fc49e81b70af610bc026848d09ae23b43a68b690e6e0eb448a421f843e253c013893b119208747c98141036a155424685790dce103c82987c10e6610bc49a421f858a000c013894f127624d447e863511b5087646d81fd119108661f980991299084646581fd11b9073e65182de837f24d44a088db11fa06ec48940998dea252a012c707129900661f48c6107ea006481e80988047) (q (ReplayFast.packedGroup 6 0x264220ac14702922752209c4870d15103e19682c70d363dd2201c38f17a50bbe18582ef065a0b7a00ec2bd0a85001e00e8006807b007401e41d7803a075a200c01d1a510ff600e895887f700747b343f3803a315a1f4c01d142d0f9e00e89bc87bb007447c43d7803a26921e3c01d16550f0600e8a62877f007454b43bb803a2b6a1dcc01d15a10ede00e8af6876b007457c43a7803a27a21cfc01d13a50e6e00e89c6872f00745804395803a288a1c1c01d154d0e0600e8a9e86f700745614373803a2b121b8c01d12910db600e894686b70074516434b803a292a1a4c01d13610d1600e8a408687007451e4337803a28ca198c01d130d0cbe00e89a6862700744c74311803a25d2185c01d15c90c2600e8a7485f300744b442f3803a29ea178c01d14d90bbe00e893085cf00744fa42df803a2aca16ec01d14110b5e00e8b2085a7007450542d1803a2cea165c01d149903261c380c885872b2437a8ac6857707f483a42ad8e0e14ca151c989012a2c0a126c42b049a109a14dc7011421093628a8ef0848b122402b423d93121bd44c542279cce04cc6f9400f83fe07f4490800f131108563a7871d0969081e287858300f1081628383c683bb1d4c2c08c6a83b700740098b1e816307ec05841d9849a3d0a0e6d00700ad06b600e8af9065e2b12071c01d141607f44d340dd81c603720d5c2d717963e420c8c06b1cd9007e0c8801f000106a63898a50834306844e286951391068634b834a81bb358470780dd060105be2b280032032009a0aecd591e0603b46d3415b803a2ec20abc31301ce03e469540e381ea038c6984155a00e003a042ce051e06039474f400f8006009c02b85110b060fea001c00f0006327c007906d00ad003e00182c5001d018e56386fd1595003e0078063001e0212031c70b00c502160428aa0801f000c00783911f4104be3688f56825714cc093c70715fd029628d84f2801f02942b284cd02aa003c09585171faa1dac27285a10b3a14dc261844f194e005c0b784150359003e0528155001e146c220400f801e1bd43808126801f04bc3858aff001e2842097c9e315ae2c5c58880b901a50496097870b024905560aa86f50e0e1c2c0018345164905560018345025f04bc37e8701164504be593871316d9049e56a89e1065e0b1c178904682371c0450740a58006023e162805680bf156c3a687510fe21c7c79c8d0708dd010600e8b6a801f08142e24003801e0104836800314b61bd452c40038082003c02f80a507ca000c83690690dea023a052c00f0082017c83483e5000641b44e48a9902b62aea047c9cb157a056c54d405f80be1c2c02f8041001e41b4042c6f51545017e020906d001e017c031c7011595017e8368aa080830104027c01d1519013600e8cec808300740078041009e133462f821500ae0ec47cf801d158a15e455980bb0099013e00e81570eee02d4296856d1f062b1455986a90752013632886f30ffe1dcc38f80851e863ddc5114041801e018c02083e5011e007402f8ab880830104027870b0099010600e804102ba2822031d06900ad013e00e80630083007402083e516a901060278029003a2a5c4e3833100821ab408d81cc80c72f5c00e8b7e80bf007454b815b138d013e00e8b1e809b00744ee815b15a1010600e8310805300745eb400f801e010402f804d0006049c0958a850e0229aa007c00f009e1a6c24c804100be159402680031ff6161416a84cd03e2018c0938441002606840d584331fe60d645d48487014a06a41df8f08801f126402f804d00063fec2c2804f05aa003c014407f948618b43158a3a8083076c266804d00be3fec001804105aa09bc0fa812f024e04ac0f8810b162e2b345188b071a1e01fa097c04d00be3fec00184cd009e07d413780410aca161416a84990d3607c40938f31014a11040d084331fe60d6400984871751049e2b2858503b204bc7b14041809a013c02f80031ff6161416a80291faa003e093800f02aa0104035870b099a09bc0f8810b03ea3a347a284d10a363d6a0edc70b009d017e026822700ad013e026804f0006017c1038a70835329cc37e8a6e80bf01340278585047a017c380804d009e017c0d4839b06f63fec266826f0b0a294c57f8b410d5a09ac1638b530aee10bc0ed82d503e22d6c24686990aaa343c68885c8835315947fd83971faa3d8c38082d503e213341378aff16b60cdc35684f90d323d6c0d58f3a80bf013c02680031ff607d41658b270af22c3c05d86510de61ffc3b9871f010a17ac51b80a71605013e00e8be5003a01341138b1e809b013c385804d07220f4406783e5009e0b5426681f104de017c0ee89ff05e61a5c3548e2e80bf01341f2805f009e077417382d503e2033c7c783cb03521a5c6fd824520850776026805f019e3e3c1e581a9035613e40dc41538dea0ba2026c04f009a1bd44f1404d809e013437a8a72809b077402f804f02a60134243851b0b410a1e37a8b10809b1bd45828a39009a2c420a9c04f1faa054c37a8b16848b03d46984153809e017c37a8557091a15941cb8f630226029c2bd81b7160a13e40a9842f1621017e02b801d07ca0b540f88d29099a41a4122826f007a085402f4245899a09bc10a8f30816f007405c80b714f5017e07180ef01ea38bc6e8805f1ad9085600e8cc883bb077402782450dea) (ReplayFast.packedGroup 6 0x12240e68007065a0b1c0208385033e04fc1228f4900521b940a883c705ce0b44179855b075e08dc3f78f390c522eaa0cfc19f091200a40268040833f122434b8040827f12240208485039a001c30382ef027e00a40cf83b906620e0434b8122833f12240cf42ef89120bbc18f848900790bbe2448485039a001c3d5803c85a31b9418582df05de0b1c1c2814c82a3091433f848509120734003833702a208ac67a813783fe00a40208137009908ae0da8e1f04d1054619b824509121214162833c826f170c0e68007026e0eec16886ab02a104de02086970b860fec11581370172017c5c7433d839a001c3d583cb068200f217ccf4903c20be415b8458866f09147a48489066e0c7c01e433799ea091218fcf4904ef073413b86f508710c1e7a4826885ef394c07d8e4085db3d741694287850e2c3a150c2ed1a85000e0018026853f1bd44f042218d5a1aa457e42158b9617cc7de87dd0a8a185a0f6c46508c208540f6417d9a963ac40c08e5e82a7054c742817b1ad1054e000818f02fa351a017c153005d07be10481ff12a9076e21f89fc839f1fac81341c589063fe2010c68d0041069605781c483470f4c5c7419f8e1601020b3c57f02cd06360d183f083073d240ed414d8742060a00cc3a1003104b61c2812c82631c043858b4080231c043858b52800b004400241059402098a029c1fb022a0e8c0a280530a3e0632029c33902460c1c360805281ef0c7c26884cf1cf5007e00f84a681a739cc18f84d31e290266136838f075e0dda018c29f0a9100ae00380d30056121c04c86fd01a500ae06986fd0062034c15082fd1e9200ac46c8105004e05a4357814d04de3a02015c03101a60a8417e8007014e3d242b282c50056033c0e7802702d23774357814d11aa23340f788ce80633d241c880311f52073a018c0d30542001c0538f490aca00c446c88d5119a0b1401588cf033e009a018c0d305420bf431280071e9215941da802702d200c41379059029a03dc0d28c911a8d034e15080071e92159446e813108e208844a682c50056073c2d080270a2a034a110c13108f624da069c0d3127904c600380a711da18947a488dd129e0bdc4a6862d0262114449b80b9058a23fc067865d07de38aa098c007014e23b44a782f7129a18b431282c107123d240988ca31e36242434b8ce91e3d04c616088dd012223fc11087670ede04c449b42f7800e029c4768f49058a121c06781cf05ee23fa150c2a106062452150c6fd0542057e0af893685430e441508007014e3d242b282c50056073c0138303122a2384477826b056e41641ab42f7856e381a150d001122107160ea81c51b2e0bdc19e415788760a82042c15701090bb60738d2482bb057419b8d18857f0e5c15f834285430bb451f4159854205621e8cd371a72039c69143b7876e262a08fc11f028e078a1dbc117162d01c60388978876b120c31c437b876614aa16cc50105b10d9e014837b005201320d1c17103450d2e34a86971579066e3ca811503350d2637a8276866f03e40758db4865f1c0419b431389ba148c26d430586ce3152169c0951a1504be16986d30d7a04ba169c2d31ebe1b1c7aa42d38d8a1b747ad4217842e1af43688e56842f39543628e5a82b310ec4b84155887626340498a3a81c705541c783d11ae2056411580e282b335c41c783d1042d00f6014821704560dcc19783b50082157c34b805702460dc40ac803c842f085c149c22b065d085e10b826984560b4a10bc21704770ed4115c6f50081085e1fd83fd005204a402086e507161bd40268057058e1a5c2278b8f042e1d3416887410ef61cb45b8905d04d20b2c1128402837f33947d2822a81770bf433182930c42090c6ca8d890bea08ec32f87db060a1fb46c380491b1d02de05b83e701760b9a0dac349056e0f9a020c0570082401c1b6408d811a0dda022c43b06260d0a020c05708aa0b746b8845b00520edc02083a507ba0d2c1bd832d058e3d241eb8115036a0ec40b8803d0d56161c7f9814f028206fc022445b82e23d2421c41239dda048a22cc3491e921092188c39b1e920c4222bc313012e3d241d3445580820edc0ff802907fe0dea186c74d0e9e1e141868f610e5908de1d181b70f0e09a411b414f822a024c71b814f1b150dae1b586b8889f1bd409b435f86be416212cc6a904b1098611a826087c7051c0a489ce82eb05d41f18ad8889b1bf43838a1088971a644cd4449827212b47bd44458b56169a221c6bd1c81110637a8370887f1bd44ff4313812e024c18942ed84ea0bb2155cb030dea2c120d1c1a3055625ba21ece3701f238ea21dc095012e109221cc3d704120db21eec6e70dca01021c9c2f904120f7213bc32f04120dc210fc33f0725028613b80a1164905d61f1814513cd05ce0b9821f087205d40c58e668873353c0bc8d3e82371c4c08d4277814209dc53944378a6236f2054c0a917d110d67ce8b3c830f045c0c344319e160b0a216c64d0c9e2ba2142c28503ea2c6a068c6a901a110ae3838b4088531c1c5a943358e0e1bf45a9420b84160dfc273420189f60802040c5610101080619a8119040110964b286f512cd0f3e1e78a4f0dea29421e7c6fd0e0e294a176c59b01262652090c121079e18bc17643cf879e2cfa20bc9610c5a264a17bc2f7135e18b44f6433d867a27aa1eac96307aa)))) (q (q (ReplayFast.packedGroup 6 0x37d46f381431c350136035830700ad010604781cd004a015c027806b00823d2405b80cf07ba07fc6f48dfb009a1bbc0a6823a80d70c0c02b4069889a3d62021c1ff1805007e0728de2802f005c0018f49060605a40348043003e0094013806b01ea14040a9406b9cba063c73b40698086007c00b8003004a01cc7a4814102f605fc0eb834102f9010e181801f1e92005c001806903ae05a4039806b01be03ac07c8129007618846ee8d8300861a2a035cf49003e005c001806902d2075c03981290076188473a868b01c203b46ed8d810087010c09b4069803e005c001802507223d240e1851d0ad219b403480f503fe05ec8008f6306220b740b484b90d2e39e2034c01f002e000c28e84991e9201a41a081d702d201ac2088405083a029c7308e63019239a2035ce5d01f23992034c01f002e000c28e8069003e01aa034c01f0cda005c001802500e63d24036862100d2387c03bc04106720132034c08502ba01a481b406d803e04a2035c03b0251005e00f8029002e1434035801f00e610040f8807c80d70e447d48f49019d005e1818016805b062c01680df01c23922016cdd701f2375200bc01f1e9200b40e68007002e01ac81e80ce80d7054403981b9031e12c200bc151000e01cc4a88017194e059481b8082805b007c03983911e92029c77085e700d600b47ec806d186e01dc15982630c4204a2016c3cb068e01ac1c885e71dc23f1c00f8f490059020e03981b903020702016c09d00ee07c401683f919ba13ba03bc07300ee01f48098c73027501de639840080d73b8408e80770145007e00f816f0055007e2b280f707960c0c7a480271f1e044c3128391036e05c40b4807304de02341af81c10106032c035801f01ea034a0e0c0730372063c6ec80df1cb906de195802700e613d428a83c907320ebc0678347048e01f40d081ff184106d61508d40835b07fc0f4419f8d323c9202ac055123504c609882aa83231c84378418986323e4a011c0230d45057e1d18b78829b0b1c196814c80bb01740e7414f82e209d40a7415b8a1e146c01b83f482a7075c101408d82a60002018c08d006103de2c1850f0b39034e07b80d282a300ec245413f8d52092209bc6890322109a088c6fd1621041e0e489e2820b112c4bb408d811a1522077c22104f9038e1ea84250c5e105a06ec99b022a031e55d811712ed02ee38580ba81871bd41db40bb8e022d6a04dc73b05b101f606e8300806f001c10c8025029600ac00c815f006e009c354807d043a3ec41de88fd0e9e1e146518bdf120e1504489407d8dea006201bc019000e0864012814b08350096220836c80370ebc136838f00360ac4125828880330fd44a7801919ea245200cc3710056232c2af807d11fe24dc01288dd018600dc476826b070e0aec0fe82b700321cfa03ec03711da24dc03e894d004a02ec46e407d86e200ac465803711da24dc0038563090e3c4446e894f0afe157c15d81fd01721cfc7b981eb03ce041c0a08188806f00dc01288dc806f031c03e838f04da0a2c1128f9901220dc401588cb129e0e2c49b857f03fa02e4229873f0e861a8c7b9877d065607ac1aa8107006e026c1708908818f24dc01288dd0afe23fc03e800706e2253c1c7802b119607f4063874d0e82114c048828d04e2038c2438f950446104a071c65d129a23fc49b80c303c20ca406782bd1c1901f6003863b129a00941b8802b119623740fe8663126e02ec05c88ed207a01f205dc3710056232c0fe847b0172024c16081c1129d00961b880070296009204dc94f006e1a5c484407d819e19741948df8808b0d64782403b8912015c67a8621091212141778f490076001c09b826880770bbc01d8621090a01f41a6809b00060f94133849d0a260b9201dc489090a00ec003862101de038a01dc0bb090a122401d862101de011405783af00820d347cf8da70dea06b2077cf49072209a409b8fa1000d02ee122838f1f5202ea071c293041200f2064c215047102ee244803b048a121405d8d71019e02dc6f440bb81c6001c1c781ff200201041348f49069100ee244803b0176387c02b40bb82a2188434186290076122424280bb068a0d0c06481e105960cbc181805f08b201141f4855d03b103263418cf502b600a41d9824320b60abc7be81048177188401d8151090a12240e68007019233d415f815b209e00a404b827f20b609cc05d40c98d0618a402b82b7039a001c181805f06ce0be41c982f30612045417680c880bf0d04121837a8077121424481cd000e00ec10981ff01de04fc0208151011e0c1c1cb811105e2156c5d582d70c52076201dc489027e01040a8848508e209140cf81b506160eec217805f078200ec6a6835a80bf12240da830b027e09147a4839f0afe02e401483bf090a0eec0cf8041018e188402f41b5827e09147a48489005201040a88485036a0b7c1c1839b017215fc604874d0ea21e6438f8b8908de0e5401d81df0ca20dca0dac19f027e09147a481c3091201043728151090a07340038471070a0b1c1968237045606d41d781b7074e116421784570e7106de0db814518120e8c18641b58dca073400381b5181205343a6830904aa0fa2115c245090a12240e68007065a0b1c0208385091204fc7a481510076010424286e5039a001c027814d045500ee1c883af003600ec8174237890a) (q (ReplayFast.packedGroup 6 0x401c4838abb0272031c07d8abf03e2110c5658001042209bc01289c88073401c483801f041225da00fc03b1e920e4400f82c5159627241e48011004e29641d681bb153100be34b86990dfa2d6a016c2090209008e0b1800d826205dc310868b0d1200348038007004600b413182650bca0d1c1a080b3053a2aac56e8d710236021c0298992805b2d0409881770c421a2c344800d200e001c0178267068e0d045558c5915ba04dc04381ff07fd008e09881770c421a2c344800d200e001c37a802d005e099c1a38341155a316456f8137010e07fc2e28023004d00be0b685e50496346c7d180b2805b18a41318265044a0cac1a38341053a2ab456f811b0d2e0b1c074812c804703648038007003e032407b805101563b9404f802d07a205e41f081b51e160592006c177021204c406b81770d121a2c006802f0bc202cc01182cd0d3a1ba404c870e8047008c01c80cb002204c409b80870d8e1b1418a4023801a04c401c8137200e001c04381ff0001003609881770d161a2401c81370d4e182409d812f01ee09bc0c88023001904ee00f813a825f04c401c813702ee1a2432480870d1618a4803800703de04bc5a083ab0b021bcc4008753077a0042097c6f5132a2cd4074838b0be23e94205408793de1bd44f6402f826205dc01c812f0192032c09b9007000e0f2c0438185058a05341c8802f03a20f240c783ad0da205d46f04185a00e001c0288217068e0f8209dc26f1c3e064201cc177039204c48038177030a00e41e58347027204ec0099012830b04c40a68f8502ee401c003862102ba1a240cf83e103e206141a08257036202cc18b821683630e3c6b882fe833f0d1c02d838d078a0d8c1ec8c7904b60a3c3444185879604c20bbc03b02c710d437e842a805b00b404f4155a00e0294092414b838e061205fc0bf000104160828697053104760f186ad0d5203bc2168a66809b00442148b5080230134008811d186e2ada08ec0d1009a2d14052801903ae03240ae8b4b0c521fd45a940d18196075a026c0110076047407b80d1009a075c0a58d7102860ec40b1800309c23db40aa86ab12f6067c570411d81a2013401d8177029635c408e83b10006009c05b8f6d0d520554012826e82ab07c40578f5102aa371a0bbc701050d034601d80a501a2001c03b8177014a034401b801081a301340d881d701f6032c06840fb8192075a068c1d90dea2d22062c9db160e0844584404d818a029402640c58076004c0528011003e0e441e483ad018a05a413780d1004e0f8c74080fb1cf507660ec86f51685076637a821113f1075e01d806c818b034406241d38076049202bc36100ad073e11f84bb015d0736104895f0dea25720d1c1470292068a0e4c0cb00d906b6052800702b604a20c8c5b10b721ac2084c42300d903c62af8190802b0eac0ee801481d3157c2ad8994817f02fc8128d20817f03c40748d66816309bc30486b10d220c82001c7010162000c08480bf0dea2c3a05fc471017e067e053814307620f2c036814107920cac5e884f506f2001c1048f96821302c4238810913ca2ca405b811c8213000c2ae87010162002c08489db160e029c0194109800602c40058471014a001c10480bf014e050c1d8803300da3db40a084f507862aba05fc6f513f102c600880030016029400380bf004e032423880f703fa0eac2c086f5165a2d0c04a8507022e02c4102873f15ce3dcc7858bbf03e22ad4073819e817f029400381fd075604243a6874f0e821e1437a8b2d088e0b6c1a98ab507ee3c2c573400380061bd44cb400388e201f40bb8002803f01f40bb400388e2000c003802700223d241c883cb07920b14036832b07320eb406784f502d209bc1f181ad139e1aa400f80be835b009c7a483e3029a044c2bc81ac831711dc0c5400b801611dc23f8b4f0dea2d42005c43508f61c1c59640038016000a0e2c0a706dd03760ff820909d20bac4aa40c7818e0b5408c80dc83831c1c12c41b980fa02720dbc077013906c60ff820912ad004600882868347275c37a89d8832b082411e410382063fca0c7cdf51c3a03ec705400f801e27820c5c47b0869062616987a70f5e3dcc3a481a282ab055434c8158804b0624012415b82b600920c0ce45004905fe0e28024819b0334012417d840e0092015c02b0049002e005802482f7112401241778c720092025c04b004905be21b80248103020401240a5814a00920b6c24d0049057620480248297052c0124013802600920a9c281004901e603c8024806700cc01241518c6600920a6cf8f0049050e7c98024826f190c01241298bae009208ecf110049046e3128024820f10cc01240f78522009207ac16d004903b60fc802481cb074c01240e39f820092070c5830049034e2ca80248197145401240c98a1e009205bc5610049029e2c280248147120c012409d8b3e0092047c59d0049020e2cb802480fb159401240778ac60092036c5a1004901ae7b5802480cb0824071404f842607fc027405786d200ec1e48124809b0134012404f853e278a026c02b07e9010e0bb802480830194736403d8236041a014c1b1004b015c67a8029004a00f2014c277004b00a402b8f49011e02dc0678017009e0fcc035804d0b8601040f8849907ca15a401280771b5e07fc0218113097e37a46f5825704ba09440ca8ded1bca) (ReplayFast.packedGroup 6 0xe440138253028e1d3c38e8be90a020094324864f006a059c13f809102ae05fc5424035858209fc50d40298012029c0708019003b00a4056401981c2002401b803d0042094c3a88731014e002480380e1007a00641c78041004200d40b4803704a61d4438f874d0e82051c23d856d003a011402380a304b239d40758452808f00240708029010d011605c8189012a011c237402181c2009a00ec041003200f405c847b01c215b400e80fd0122009c004838f0172038401b82530e9a1d04024825917e6069c08980450042016c1d78a5a808b03840048045006d01260708009006e0eb4010804586561f62020c00900320e3c01e80b908f6038401b802704a61d4439880410236005c2854041801203840148192803300f405c847b01c2002401b856d0a7201040138253028e1d44398804505820ae407f8101170202440398017132a064c4b580e300320d04121804904bd011600480e1084a0c0c10d4041807a03840048037008a0b04524821b008200645144045838600f423d80e1001200dc0278019008a01040a78a48809f11ec0708009006e086c049816102ce051c57a404581c2002401b8a291582024c0a381668083094c0a3809b0e9d00f633180a700d100d60048029875a0d04010c3c5001100667858008802b00e46c6400982aa00f400a8011017200f404f8008802b005401e80b900a5005601080098012005401c8dea8013005407080a7019e04cc00c800920e200a2004c0a7019e01041548015006a002405380cf00820aa401d8f7d20260a9415384a1007a14e429688b903fe1f3c7fc8006808300f404f8019002a03840538133064e002600480e100821c04142404180320002014c01901c2029c0998015004e00a410c841501de2b4c73e40298dfa0022010c009014e1bf4386401981c2029c09980cf002a09bc01a80a7019e038413783b3055202c2004c01501c2029c0208009019e04cc01a83b30166090c0584009803200f40ff8015001200e402740098012004400c803d01c2009c02a82530e9e1c743a8871f017201040a38015014e15b404280350166090c67d804506721924329806f0d4e1114010831d154611bc5f482f5160a2c5c0e8802880ab0104004803d003207fc00a833b010a013a020c03d003207fc0708027028e00540538054801300f400c81ff01c2009c0a38015014e0104004805582d209bc02a833b1cbd015656b81f5049d010601e801903fe005405380cf0cba0ba402080a11bf1010619d804e801300e401e801903fe038401381470a72010400486a70fca3b9c02a8b2514722c4423d82c10172059c7f78091012e1234582817f162d01561ce8bb51ee61e4c1be81a8808300640708501004d00261d9801501c2029c121907101b602f4191800902660ad416782951f4e018411a825e807b00540708027014e01044f1801901520cec0278055007a02161d980e1014e00ec01a82430caa02cc22280b11e4200240998295008a02140e8862120960982059c243076603840539071064604cc18d40558032029c070816904de27640a485c6809f029c06782e91bd500d607080a720b609fc099836a802b005401a8041814e1c0414f403581b2029c00a81db006a22e4070802712be278c00c837f00961a5414d4015814e00d445c80d901c2009c00a8019008226744c58201041a25e419f898280830384013805d162e1c2c5ad40158166034c27a80a7006a22e406c80e1004e1aa40008e250e02056c0a38015018a07b4732403581b2037c092803b0c4203a4008866301c2029c036815b009e12c4128840d0832095c3eb8041006a3adc7618df11d3608a42e5824100a900d60738de71bea37bc01a8dec81d3029c29690131efa1f3c1f687a081bf057409240d9819602ce0e9806c815b023401b81a3004d0236137900702d202347408e7b01f203cc0738d471b0a32446f1408da00e05a413780371cf6028c0468e89015a351c20f86dd1d0902b600b80ac811b108420e808c815b037c0758de3047e3612043c13f027901067518de9010e118c0208ea08153084c00c409f83fe0fd2043cea31bd21194755405d8af6051c28081170ab206741a8804b1f2e1b0c1824037a00e00da029cb730e26044201cc32b0796017401c81250072401c01b83330672014c21886fd0e0e3c2c56540538a661bf4093404b815a09e201cc6df0daa1b8401c80a5065609bc222809f07ea014c19d83390dea2c6455086210096003c4f08211162a032c043404b85922c64053804b131208240198fbf162a1cd413c81170ab228dc3de87491ab5021e01d8f471eaa00443468f210f66183c7a984611e7d00e619583cb014a0fd404386d50d920cac19d83330672016402986f515422c6458a80db0af229c41d480a900960c944c48141007102a600784cb13c1027e19583ca810f1b8436486df0c42032c7ab405380a6017607d812480a70cec1998ad706722a8c58d805d024a014c593405d86760ccc37086d50d921b7c0928b1b15ae021c02e8147038a278a02ecb1b062618847418e891d0e032c3468f21162e06cc2f68be91cde15dc02e408780762c6c0a081c9162e2fa42bb801080a700ec3e087c50e821d54029898b0026278c129801080a708245f98b710226087c51c4039815209e2012c57b0172094c7f787510a52412200fc01f0072))) (q (ReplayFast.packedGroup 6 0x460038058801b001c0068058801f02b4003814a801b01140068f49001e0124000400f80ee00da006c04507623db400e400b808a07c47a48035008205646cb802d1b99001e0098007001a078400580a3005200440158649001e033c022801500860eac651834f0065003e003800d0026002c0518029012a005c0b881fd038602e400c80491ade01446e98117001d0066003800d0026002c0518029002218a404a8017038602e400d8025015e008c00c80010065009601c8d72804708b4677401b8026002c0518007002e070c0248001068e00ca00cc00b0026028c01480cb005e101c0158649002e001c0e181e1039e02bc0558ee51c3e00640c0805d00620232005c00703fa003405c801b1be2007c005401b803e07840068013000e07f40e1805b005208fc04a8d90802b078400d4013804a008c38386fd002e001c0be8015004e004c5ad402f800e07f400680b90afe157404a83db0e8a1d440e58351171d00ae00381fd001a02e42bf823108de0d4403d87b6802f005c0224025800e07f40068095002219943398074802f401c0294007801a02e4022802b00fa005c08d80071f86009404881ff075a11c40fb8089008d00ae030802b0dea00ba030c6fd0e0e26b200ec0610e0e00ca007c0bb001d003619a800d0dea0072031cf4900b1006e00d86a28033401c70f81648003000400c40618002018a02ec0010239016e000818a801700040054059800201a202ac00100c9014e0008218809f000407740318002047a004c0090061013600081a4809700240bd404980120202023c00102550116000812480870004090404180020f3201fc009182100f60048b96807700043f240378012039201ac00103a900ce00082c2805f00044d4402b800226aa014c00108690096004809c80430024047401f801206da00ac00901e9004e0fd805c802307f40c4400d80222d3a003d0070055000e02b80428003002401d81b9014a00041fa8013000208f4004803b002600040068003022e03b458a4003801200ec076801f0042002401d80030026007c0008059014a0344003833f036e00340008013162a141c00a8559003e029458182a300a217ec6c687430c4203243dd8d95004e1b6425440158012000400f8013014a04a415180511b250036009800101a2030c004803b0006004c00f800100b202940688007067e009404e8077001a014404a8014804b007c010c0030026000402c80a5000e0cfc01c8e38800f04e40c681f102163902000c03b0002054c01340018012029401d809d00ee001c021853502de0f2c1a3807d02f601b427a854b065633d400f8003099a09bc00081f300421aa454d401f8012000c01d80fb004e007c1e58cf5006e0d1c04e815d041201f405b8629130225b43fa897c803f002401d81b9001200ec0db80a50026065400340138e021c2c0048013007606e44d640138012004c1bf820f035a00cc0eb80c9004e1c0405d804b030e082c34a814106de2842009c0030e021c2c57f40038012029401d8003013a01dc00383cb016e091c021853500fa0d1c0b7817b00da13d42a5832b00260824010801f004a0f7c08b8c3f0e7e1d0c7b9873b005200bc4e281af1d5a039c0af402f8012000c052803b013a01dc0038013016e0f2c1a3832b0a9601b427a80430a6a01f40b7817b0042007c37a834a80530024052803b013a01dc003806d09ea01f41e5832b028635c40a080af033201cc4a840258a8e39040a0814502860682010c209022a10f40cd4013801200ec001809d016e0f2c1a380a500ee001c03e80430a6a05bc0bd8247020a004c06386f500e1004e17b8e4c80070bf40018013042603ec0608026802702941fa4003814a0fd40048013000600ec076800e80270bf401d81530509003e58b86f51629000e283849905fa00ec0108027001e000464680030d2a032476540038012126417e803b0042009c0078001191a141c1998b27074a004c4c48559022e09ec550802513c200a40a08375020e29c405a802f146e0adc14b80c900f20794001402f80123fcc1b2835906c6041c01d80a5045a06ac39a822f12a200fc0814029822e0c3a012c3a50269004e00481b8801f00ec10481ff002626240c1800e80271bd401d898b0026278a010c00905fa13341378001041206e411e4019803200844d486fd1359008601082d50032031c0f8900702721a64141402185aa006406381f1200e04e45998b5713360ce42ae8209005e048c727834115d9006600c80210412157c012807f0d2e008c31581231c3e2baa012c209070a1a5c078402180321c1c4cc401980321c1c37a89aa8033006410481bf004618c470f83ce8033006415685570d3604641c29007081e0cb416380dd00461fe4171862b0efe256c39e81450a0e065a00cc5570d3604641c282d503e2401c09c83b11c820ab42078b6900c90026010801901c2002401b80a719ea02b40ff81c680330384013801901c20024053802500120f2c1a08008804b1aa405640198032034c0108009200e03840538cf502d202b41af8e651cba039c07c80f31bb234fc6488d7e80330384013806d003200740708009006e029c01d8a0f028e02e42808009200e03840538226803b00445a84019809a03840048019004a0e3c053801c804b00f400c847b01c2002401b80a70ada14e4056802906ba) (q (ReplayFast.packedGroup 3 0x7c00280c9002209bc0b88045000e0ec401f814302d6009c001814d001a3b9405f81c1009d001e0028011008a03240074005808a000c0a6801102e2004c006817302a20bec06b895100ae001400380d511ae019c04c4007800e0114001814d039900160038045000605340088171002600340b9815105f600140264013819a0114001814d0026000400a838d071e02bc00540158df60112009c0b70041004667a8044800b00d4006805509d5000e02281710026005409c8005016e00440de813702860ec4001804b004201ac0458233007a310401d805e802b001c03180448027004c022838d07d60042009c3470089) (ReplayFast.packedGroup 1 0x17001a01140038143002205c41d8803f000a03240b5810d021e1fdc06581bd0006053402b808301460004772803d001240f41c6800a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23323 : (runProg 6 (evenMask 217) (s23323,get4 s23323 0) p23323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z783,Z5298,Z783,Z783⟩,⟨(R u100 Z1847 100),Z6200,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2602 113),Z7087,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z218,Z4520,Z218,Z218⟩,⟨Z1111,(R (R Z5565 u103 103) u127 127),Z1111,Z1111⟩,⟨(R u8 Z2050 8),Z6434,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2878,Z7375,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z378 8),Z4980,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1368,Z5720,Z1368,Z1368⟩,⟨(R u60 Z2252 60),Z6664,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7625,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z574,(R Z5136 u126 126),Z574,Z574⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6920 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5437,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1863 100),Z6274,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 (R u84 Z2673 84) 100),Z7148,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨Z290,(R Z4666 u126 126),Z290,Z290⟩,⟨Z1169,(R Z5606 u126 126),Z1169,Z1169⟩,⟨Z2151,(R Z6478 u88 88),Z2151,Z2151⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7425 u80 80) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R Z5010 u126 126),Z489,Z489⟩,⟨Z1407,(R Z5746 u127 127),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6729,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,(R Z7665 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z595,(R Z5182 u127 127),Z595,Z595⟩,⟨(R u29 Z1564 29),Z6018,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6956,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R Z5483 u103 103),Z962,Z962⟩,⟨Z1943,(R Z6326 u80 80),Z1943,Z1943⟩,⟨Z2783,(R Z7199 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z316,Z4912,Z316,Z316⟩,⟨(R u8 Z1217 8),(R Z5642 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2183,Z6536,Z2183,Z2183⟩,⟨(R u60 Z3055 60),(R Z7459 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R Z5045 u126 126),Z512,Z512⟩,⟨(R u84 Z1444 84),(R (R Z5816 u126 126) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),(R Z6767 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7787,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5233 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1627,Z6074,Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7011,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4420 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5526,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1983,Z6386,Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7297 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z360 8),Z4954,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1329,(R Z5680 u103 103),Z1329,Z1329⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7514,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z555,Z5093,Z555,Z555⟩,⟨(R u93 Z1488 93),(R Z5858 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z6826 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7846,Z3500,Z3500⟩⟩,⟨⟨Z724,(R Z5266 u126 126),Z724,Z724⟩,⟨(R Z1734 u36 36),Z6138,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2553 113),Z7065,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z788 8),(R Z5305 u126 126),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u100 Z1851 100),Z6214,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2612 113),(R Z7111 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R Z5575 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6450 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7386,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4990 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5726 u103 103),Z1377,Z1377⟩,⟨(R u60 Z2261 60),Z6680,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7640 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z579,(R Z5146 u126 126),Z579,Z579⟩,⟨(R u29 Z1509 29),Z5986,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6933 u80 80),Z2435,Z2435⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R Z5442 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1868 100),Z6288,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2734,Z7155,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),(R Z4704 u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,Z5621,Z1193,Z1193⟩,⟨Z2159,(R Z6488 u88 88),Z2159,Z2159⟩,⟨(R u60 Z3005 60),(R (R Z7429 u80 80) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z497,Z5025,Z497,Z497⟩,⟨Z1411,(R Z5789 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z6736 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R Z7673 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z5188 u126 126),Z605,Z605⟩,⟨(R u29 Z1568 29),Z6030,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z6973 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4246 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,(R Z5498 u127 127),Z988,Z988⟩,⟨Z1957,(R Z6341 u80 80),Z1957,Z1957⟩,⟨Z2787,(R Z7230 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),(R Z4919 u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5649 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7466 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z522,(R Z5050 u127 127),Z522,Z522⟩,⟨Z1451,(R (R Z5826 u103 103) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R (R Z6781 u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7801,Z3458,Z3458⟩⟩,⟨⟨Z694,(R Z5245 u126 126),Z694,Z694⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6102,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2524 49),Z7022,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4442,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5534 u103 103),Z1042,Z1042⟩,⟨Z1994,Z6408,Z1994,Z1994⟩,⟨Z2846,(R Z7301 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z364 8),Z4962,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1348,(R (R Z5686 u103 103) u127 127),Z1348,Z1348⟩,⟨Z2236,Z6606,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7540,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z561,Z5110,Z561,Z561⟩,⟨(R u93 Z1492 93),(R Z5865 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6867,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3528⟩,⟨⟨Z747,Z5280,Z747,Z747⟩,⟨(R u100 Z1750 100),Z6150,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2557 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z792 8),(R (R Z5312 u126 126) u127 127),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u100 Z1855 100),(R Z6246 u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2616 113),(R Z7116 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4550 u127 127),Z247,Z247⟩,⟨(R Z1147 u88 88),(R Z5582 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6458 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R Z7403 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4998,Z455,Z455⟩,⟨Z1388,(R (R Z5731 u103 103) u127 127),Z1388,Z1388⟩,⟨Z2275,Z6703,Z2275,Z2275⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7652 u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z584,Z5161,Z584,Z584⟩,⟨(R u93 Z1529 93),Z5996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2455 64),(R Z6938 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5457,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1886 45),(R (R Z6303 u80 80) u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,(R Z7173 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z298,(R Z4716 u126 126),Z298,Z298⟩,⟨(R Z1198 u88 88),(R Z5626 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2174,Z6504,Z2174,Z2174⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7437 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z503,(R Z5031 u103 103),Z503,Z503⟩,⟨(R u60 Z1420 60),Z5798,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),Z6745,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R Z7685 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z617 u80 80),Z5217,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1582 93),Z6046,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z6977 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1023 84),(R Z5505 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1966,(R Z6354 u88 88),Z1966,Z1966⟩,⟨Z2807,Z7254,Z2807,Z2807⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4926,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7480 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z539,Z5058,Z539,Z539⟩,⟨(R u29 Z1468 29),(R (R Z5834 u103 103) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R Z6790 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7815,Z3464,Z3464⟩⟩,⟨⟨Z715,Z5252,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6114,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z7034,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4466 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z5540 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R u64 Z2854 64),Z7329,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z368 8),Z4968,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1354,Z5694,Z1354,Z1354⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,⟨Z3183,Z7559,Z3183,Z3183⟩⟩,⟨⟨Z565,Z5118,Z565,Z565⟩,⟨(R u93 Z1496 93),(R Z5907 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z6889 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3538⟩,⟨⟨Z768,(R Z5285 u103 103),Z768,Z768⟩,⟨(R Z1788 u36 36),Z6172,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2577 49),(R Z7074 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1859 100),Z6260,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2660 100),Z7137,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z267,(R Z4620 u127 127),Z267,Z267⟩,⟨Z1154,(R Z5596 u126 126),Z1154,Z1154⟩,⟨Z2136,(R Z6468 u88 88),Z2136,Z2136⟩,⟨(R u60 Z2962 60),(R (R Z7411 u80 80) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z475,Z5005,Z475,Z475⟩,⟨Z1396,(R Z5741 u126 126),Z1396,Z1396⟩,⟨(R u100 Z2283 100),(R Z6719 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3320,(R Z7661 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z590,Z5174,Z590,Z590⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R Z2482 u128 128),(R Z6943 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),(R Z5463 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1931,(R Z6316 u80 80),Z1931,Z1931⟩,⟨Z2773,(R Z7191 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z309 8),Z4904,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1205,Z5633,Z1205,Z1205⟩,⟨Z2178,Z6520,Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7451 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z508,Z5037,Z508,Z508⟩,⟨(R u60 Z1429 60),(R Z5806 u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),Z6756,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,Z7725,Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5228,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6996,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4402,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),(R Z5519 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1970,Z6369,Z1970,Z1970⟩,⟨(R Z2835 u127 127),Z7285,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u8 Z356 8),Z4933,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1321,Z5674,Z1321,Z1321⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7493,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z545,Z5068,Z545,Z545⟩,⟨(R u93 Z1484 93),(R Z5849 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R Z6818 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,Z7825,Z3489,Z3489⟩⟩,⟨⟨(R Z719 u80 80),(R Z5257 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7053 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4500,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1099,(R Z5560 u103 103),Z1099,Z1099⟩,⟨(R u8 Z2039 8),Z6426,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2860 64),(R Z7340 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4974,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1358,(R Z5701 u127 127),Z1358,Z1358⟩,⟨(R u60 Z2245 60),Z6648,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 Z3267 64),Z7581,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z569,(R Z5126 u127 127),Z569,Z569⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6905 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3547⟩,⟨⟨(R Z774 u80 80),(R (R Z5290 u103 103) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1800 100),(R Z6186 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2588 49),(R Z7078 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z784,(R Z5301 u126 126),Z784,Z784⟩,⟨(R u100 Z1848 100),Z6202,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2603 113),(R Z7095 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z5568,Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z6436,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7377,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4984,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z5723 u126 126),Z1369,Z1369⟩,⟨(R u60 Z2254 60),Z6668,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 Z3272 64),(R Z7635 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z576,(R Z5137 u127 127),Z576,Z576⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6924,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z4124,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z5438,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1864 100),Z6276,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2708 113),Z7149,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,(R Z4686 u126 126),Z291,Z291⟩,⟨Z1172,(R Z5607 u127 127),Z1172,Z1172⟩,⟨Z2152,(R Z6482 u88 88),Z2152,Z2152⟩,⟨(R Z2996 u124 124),(R (R Z7426 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z491,(R Z5011 u127 127),Z491,Z491⟩,⟨Z1408,(R Z5748 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6731,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,(R Z7667 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z599,Z5183,Z599,Z599⟩,⟨(R u29 Z1565 29),Z6020,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6963,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z967 84),Z5490,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1946,(R Z6328 u80 80),Z1946,Z1946⟩,⟨(R Z2784 u126 126),(R Z7200 u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z320,(R Z4913 u103 103),Z320,Z320⟩,⟨(R u8 Z1221 8),(R Z5645 u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2184,Z6538,Z2184,Z2184⟩,⟨(R u60 Z3056 60),(R Z7462 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z517,(R Z5046 u127 127),Z517,Z517⟩,⟨Z1445,(R (R Z5821 u103 103) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6771,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7789,Z3454,Z3454⟩⟩,⟨⟨Z671,(R Z5234 u127 127),Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),Z6080,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z7012,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5527,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1984,Z6390,Z1984,Z1984⟩,⟨Z2840,(R Z7298 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z361 8),Z4957,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1330,(R Z5681 u103 103),Z1330,Z1330⟩,⟨Z2231,Z6596,Z2231,Z2231⟩,⟨(R u60 Z3072 60),Z7523,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z557,Z5098,Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z5859 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6831,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨Z729,(R Z5267 u127 127),Z729,Z729⟩,⟨(R Z1735 u36 36),Z6142,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2554 113),Z7066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z789,(R Z5306 u127 127),Z789,Z789⟩,⟨(R u100 Z1852 100),Z6228,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2613 113),(R Z7112 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4540,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R Z5576 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6452 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7390,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4991,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R Z5727 u103 103),Z1380,Z1380⟩,⟨Z2269,Z6682,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7641 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z580,(R Z5147 u127 127),Z580,Z580⟩,⟨(R u29 Z1510 29),Z5988,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u64 Z2449 64),(R (R Z6934 u80 80) u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),Z5448,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1869 100),(R Z6294 u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2748,Z7163,Z2748,Z2748⟩⟩,⟨⟨(R Z295 u72 72),(R Z4706 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1195 u88 88),(R Z5623 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,Z6496,Z2165,Z2165⟩,⟨(R u60 Z3006 60),(R (R Z7430 u80 80) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z498,(R Z5027 u126 126),Z498,Z498⟩,⟨Z1413,(R Z5791 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6737,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R Z7676 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z607,(R Z5189 u127 127),Z607,Z607⟩,⟨(R u29 Z1569 29),Z6034,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z6974 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4250 u127 127),Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z5501 u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1961,(R Z6342 u80 80),Z1961,Z1961⟩,⟨Z2795,(R Z7233 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4920 u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5652 u126 126) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z6552,Z2188,Z2188⟩,⟨(R u60 Z3060 60),(R Z7471 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z528,(R Z5052 u126 126),Z528,Z528⟩,⟨(R u84 Z1453 84),(R (R Z5827 u103 103) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2329,(R Z6782 u80 80),Z2329,Z2329⟩,⟨Z3460,Z7806,Z3460,Z3460⟩⟩,⟨⟨Z695,(R Z5246 u127 127),Z695,Z695⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6106,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2525 49),Z7027,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5535,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1996,Z6410,Z1996,Z1996⟩,⟨Z2847,(R Z7305 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z365 8),(R Z4964 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1349,Z5689,Z1349,Z1349⟩,⟨Z2237,Z6608,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7542,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z562,(R Z5114 u127 127),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5868 u126 126) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6876,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3531⟩,⟨⟨Z748,Z5281,Z748,Z748⟩,⟨(R u100 Z1752 100),Z6154,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2558 113),(R Z7071 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z794 8),Z5420,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u100 Z1856 100),(R Z6248 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2617 113),Z7120,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4552 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1148,(R Z5583 u127 127),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R Z6460 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7406 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z5000 u126 126),Z459,Z459⟩,⟨Z1391,Z5733,Z1391,Z1391⟩,⟨(R u100 Z2277 100),Z6704,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7653 u88 88),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z585,(R Z5163 u126 126),Z585,Z585⟩,⟨(R u93 Z1531 93),Z5998,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2457,(R Z6939 u80 80),Z2457,Z2457⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4168,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z924 84),Z5459,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1906 109),(R Z6308 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z7181,Z2763,Z2763⟩⟩,⟨⟨(R Z299 u72 72),(R Z4720 u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1199 u88 88),(R Z5627 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,Z6508,Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7439 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z504,(R Z5032 u103 103),Z504,Z504⟩,⟨(R u60 Z1423 60),(R Z5800 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z6748,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3410,Z7705,Z3410,Z3410⟩⟩,⟨⟨Z618,Z5218,Z618,Z618⟩,⟨(R u93 Z1590 93),Z6052,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z6979 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4362 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1024 84),(R (R Z5508 u126 126) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1967,Z6358,Z1967,Z1967⟩,⟨Z2817,Z7269,Z2817,Z2817⟩⟩,⟨⟨(R Z352 u103 103),Z4928,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z5659,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6572,Z2199,Z2199⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7481 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z542,Z5062,Z542,Z542⟩,⟨(R u29 Z1469 29),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),(R Z6791 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩,⟨⟨Z716,Z5253,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7038 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R u93 Z1082 93),(R Z5541 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,⟨(R u64 Z2855 64),(R Z7334 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z369 8),Z4970,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1355,(R Z5696 u126 126),Z1355,Z1355⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,⟨Z3237,(R Z7570 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z566,Z5120,Z566,Z566⟩,⟨(R u93 Z1497 93),Z5935,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6890,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3540⟩,⟨⟨(R Z771 u80 80),(R Z5286 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1789 u36 36),(R Z6174 u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2578 49),(R Z7075 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4114 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5430 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1860 100),Z6264,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2661 84),Z7145,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z281,(R Z4636 u103 103),Z281,Z281⟩,⟨Z1155,(R Z5597 u127 127),Z1155,Z1155⟩,⟨Z2144,(R Z6470 u88 88),Z2144,Z2144⟩,⟨Z2965,(R Z7415 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z478,Z5006,Z478,Z478⟩,⟨Z1400,(R Z5742 u127 127),Z1400,Z1400⟩,⟨(R u100 Z2286 100),Z6720,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3328,(R Z7662 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z591,(R Z5176 u126 126),Z591,Z591⟩,⟨(R u29 Z1555 29),Z6010,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2483 u80 80),(R Z6944 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4186 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z958 u20 20),Z5474,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1936,(R Z6318 u80 80),Z1936,Z1936⟩,⟨Z2776,(R Z7194 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z310 8),Z4906,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1209 8),(R Z5636 u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2179,Z6524,Z2179,Z2179⟩,⟨(R Z3051 u127 127),(R Z7453 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z509,(R Z5040 u126 126),Z509,Z509⟩,⟨(R u60 Z1432 60),(R Z5810 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z6757,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z7730,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5229,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1623,Z6062,Z1623,Z1623⟩,⟨(R u113 Z2516 113),Z7001,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4408,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),(R Z5520 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1971,Z6371,Z1971,Z1971⟩,⟨(R Z2836 u103 103),Z7290,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4935 u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1322,Z5675,Z1322,Z1322⟩,⟨Z2213,Z6582,Z2213,Z2213⟩,⟨(R u60 Z3068 60),(R Z7504 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z547,Z5069,Z547,Z547⟩,⟨(R u93 Z1485 93),(R (R Z5852 u126 126) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z6821 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z7830,Z3495,Z3495⟩⟩,⟨⟨(R Z720 u80 80),(R Z5260 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z7056 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4506 u126 126),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1106,(R Z5561 u103 103),Z1106,Z1106⟩,⟨(R u8 Z2040 8),Z6428,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2867,(R Z7341 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z373 8),Z4975,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1359,(R Z5703 u126 126),Z1359,Z1359⟩,⟨Z2246,Z6654,Z2246,Z2246⟩,⟨(R u64 Z3268 64),Z7586,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z570,(R Z5130 u103 103),Z570,Z570⟩,⟨(R u29 Z1501 29),Z5966,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6909,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3564⟩,⟨⟨Z778,(R (R Z5291 u103 103) u127 127),Z778,Z778⟩,⟨(R Z1817 u103 103),(R Z6188 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7079 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z785 8),(R Z5302 u127 127),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u100 Z1849 100),Z6208,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2604 113),(R Z7107 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,(R Z5571 u127 127),Z1119,Z1119⟩,⟨(R u100 Z2068 100),Z6440,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2889 u88 88),Z7381,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z429,Z4986,Z429,Z429⟩,⟨Z1370,(R Z5724 u127 127),Z1370,Z1370⟩,⟨Z2255,Z6676,Z2255,Z2255⟩,⟨(R u64 Z3273 64),(R Z7636 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z577,Z5141,Z577,Z577⟩,⟨(R u29 Z1507 29),(R Z5982 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6930,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5439,Z883,Z883⟩,⟨(R u100 Z1866 100),Z6280,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2720 113),Z7150,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R Z4690 u127 127),Z292,Z292⟩,⟨Z1186,Z5618,Z1186,Z1186⟩,⟨Z2154,(R Z6484 u88 88),Z2154,Z2154⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7427 u80 80) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z492,(R Z5021 u103 103),Z492,Z492⟩,⟨Z1409,(R Z5749 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6732,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,(R Z7670 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z600,(R Z5185 u126 126),Z600,Z600⟩,⟨(R u29 Z1566 29),Z6022,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6966,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4210,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),(R Z5492 u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1948,(R Z6330 u80 80),Z1948,Z1948⟩,⟨(R Z2785 u126 126),Z7207,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z340,Z4916,Z340,Z340⟩,⟨(R Z1223 u20 20),(R Z5646 u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2185,Z6544,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7464 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z518,Z5047,Z518,Z518⟩,⟨(R u84 Z1447 84),(R (R Z5822 u103 103) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2325 109),Z6772,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7794,Z3455,Z3455⟩⟩,⟨⟨Z692,Z5240,Z692,Z692⟩,⟨(R (R Z1654 u88 88) u128 128),Z6082,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2522,Z7013,Z2522,Z2522⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5528,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1987,(R Z6402 u88 88),Z1987,Z1987⟩,⟨(R u64 Z2842 64),(R Z7299 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4958 u103 103),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1341,(R Z5682 u103 103),Z1341,Z1341⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7531,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z559,(R Z5100 u126 126),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5862 u126 126) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6856,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3506⟩,⟨⟨Z745,(R Z5277 u103 103),Z745,Z745⟩,⟨(R Z1736 u36 36),Z6146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2555 113),(R Z7068 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,(R Z5308 u126 126),Z790,Z790⟩,⟨(R u100 Z1853 100),Z6238,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2614 113),(R Z7114 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4546 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u88 88),(R Z5579 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6454 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7395,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5728 u103 103),Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z6696,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u64 Z3278 64),(R Z7644 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z581,Z5158,Z581,Z581⟩,⟨(R u93 Z1527 93),Z5990,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2452 64),(R Z6935 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z920 84),Z5449,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u100 Z1870 100),(R Z6300 u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2749,Z7165,Z2749,Z2749⟩⟩,⟨⟨(R Z296 u72 72),(R Z4708 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1196 u88 88),(R Z5624 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,⟨(R u60 Z3009 60),(R (R Z7431 u80 80) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z501,(R Z5028 u127 127),Z501,Z501⟩,⟨Z1416,(R (R Z5794 u103 103) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6740,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3366,(R Z7679 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5192 u126 126) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6042 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6975 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4252 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1018 84),(R Z5502 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1962,(R Z6343 u80 80),Z1962,Z1962⟩,⟨Z2796,(R Z7235 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4922,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R Z7472 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z531,(R Z5053 u127 127),Z531,Z531⟩,⟨(R u84 Z1456 84),(R (R Z5831 u103 103) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2330 45),(R Z6785 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7808,Z3462,Z3462⟩⟩,⟨⟨Z696,Z5249,Z696,Z696⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6108,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2526 49),Z7028,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4454,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5537,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1999,Z6412,Z1999,Z1999⟩,⟨Z2850,Z7312,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z366 8),(R Z4965 u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1350,(R Z5691 u126 126),Z1350,Z1350⟩,⟨Z2238,Z6610,Z2238,Z2238⟩,⟨(R u64 Z3169 64),Z7543,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z563,Z5115,Z563,Z563⟩,⟨(R u93 Z1494 93),(R (R Z5871 u126 126) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6881,Z2382,Z2382⟩,Z3533⟩,⟨⟨Z750,(R Z5283 u126 126),Z750,Z750⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨Z2575,(R Z7072 u80 80),Z2575,Z2575⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z795 8),Z5425,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u100 Z1857 100),Z6252,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2628,Z7121,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z262 8),Z4608,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1149,(R (R Z5586 u126 126) u127 127),Z1149,Z1149⟩,⟨(R u109 Z2122 109),(R Z6462 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2958 60),(R Z7408 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z471,(R Z5001 u127 127),Z471,Z471⟩,⟨Z1394,(R Z5736 u126 126),Z1394,Z1394⟩,⟨(R u100 Z2279 100),Z6713,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7658 u88 88),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z586,(R Z5164 u127 127),Z586,Z586⟩,⟨(R u93 Z1532 93),Z6002,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,(R Z6940 u80 80),Z2466,Z2466⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5460,Z934,Z934⟩,⟨(R Z1920 u103 103),(R Z6310 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,(R Z7188 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z300,(R (R Z4730 u126 126) u127 127),Z300,Z300⟩,⟨Z1200,(R (R Z5630 u103 103) u126 126),Z1200,Z1200⟩,⟨Z2176,Z6512,Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7442 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z506,(R (R Z5034 u103 103) u126 126),Z506,Z506⟩,⟨Z1425,(R Z5801 u127 127),Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R Z6749 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,Z7706,Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5220 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),(R Z6054 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6984,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4366 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),Z5515,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨Z2820,Z7280,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z354 8),(R Z4929 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,(R Z5661 u126 126),Z1307,Z1307⟩,⟨Z2205,Z6576,Z2205,Z2205⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7484 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z543,Z5064,Z543,Z543⟩,⟨(R u29 Z1473 29),(R Z5845 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6798,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7820,Z3467,Z3467⟩⟩,⟨⟨Z717,Z5254,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7041 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4472,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1095,Z5554,Z1095,Z1095⟩,⟨Z2033,Z6420,Z2033,Z2033⟩,⟨(R u64 Z2858 64),(R Z7335 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z370 8),(R Z4971 u103 103),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1356,(R Z5697 u127 127),Z1356,Z1356⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7573 u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z567,Z5122,Z567,Z567⟩,⟨(R u93 Z1498 93),Z5954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6893,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3542⟩,⟨⟨(R Z772 u80 80),(R Z5287 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1791,Z6178,Z1791,Z1791⟩,⟨(R u49 Z2579 49),(R Z7076 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4116 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1861 100),Z6268,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z7146,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z282,(R (R Z4644 u103 103) u126 126),Z282,Z282⟩,⟨Z1158,Z5601,Z1158,Z1158⟩,⟨Z2145,(R Z6472 u88 88),Z2145,Z2145⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7421 u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z486,Z5007,Z486,Z486⟩,⟨Z1402,Z5743,Z1402,Z1402⟩,⟨(R Z2291 u124 124),Z6723,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3333,(R Z7663 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z593,(R Z5177 u127 127),Z593,Z593⟩,⟨(R u29 Z1556 29),Z6014,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6951,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4188 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),Z5476,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1937,(R Z6320 u80 80),Z1937,Z1937⟩,⟨(R Z2781 u126 126),(R Z7195 u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z314,Z4907,Z314,Z314⟩,⟨(R u8 Z1211 8),(R Z5637 u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2180,Z6528,Z2180,Z2180⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7454 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z510,(R Z5041 u127 127),Z510,Z510⟩,⟨Z1440,(R Z5812 u126 126),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6761,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7761,Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5230,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u64 Z1624 64),Z6064,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z7009,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4414 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),Z5521,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1972,Z6374,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7295 u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4936 u127 127),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1327,(R Z5678 u126 126),Z1327,Z1327⟩,⟨Z2214,Z6586,Z2214,Z2214⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7507 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z548,(R Z5071 u126 126),Z548,Z548⟩,⟨(R u93 Z1486 93),(R Z5855 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z6822 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,Z7835,Z3496,Z3496⟩⟩,⟨⟨(R Z721 u80 80),Z5263,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z7060,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4510 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1107,(R Z5562 u103 103),Z1107,Z1107⟩,⟨(R u8 Z2045 8),Z6430,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2869,Z7351,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z375 8),(R Z4977 u126 126),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1360,(R Z5704 u127 127),Z1360,Z1360⟩,⟨(R u60 Z2248 60),Z6656,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7597,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z572,Z5131,Z572,Z572⟩,⟨(R u29 Z1502 29),(R Z5970 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6915,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3566⟩,⟨⟨(R u8 Z779 8),(R Z5296 u126 126),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u100 Z1845 100),Z6194,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2590 49),(R Z7080 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4052,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z786 8),Z5303,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u100 Z1850 100),Z6212,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2605 113),(R Z7110 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4532,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5573,Z1140,Z1140⟩,⟨Z2070,Z6444,Z2070,Z2070⟩,⟨(R (R Z2890 u88 88) u128 128),Z7385,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4989 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,(R Z5725 u103 103),Z1374,Z1374⟩,⟨(R u60 Z2258 60),Z6678,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7637 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z578,Z5143,Z578,Z578⟩,⟨(R u29 Z1508 29),(R Z5984 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z6932 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u20 20),(R Z5441 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u100 Z1867 100),Z6284,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2726 113),Z7152,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,(R Z4702 u126 126),Z293,Z293⟩,⟨Z1191,Z5620,Z1191,Z1191⟩,⟨Z2156,(R Z6486 u88 88),Z2156,Z2156⟩,⟨Z2999,(R (R Z7428 u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z496,Z5024,Z496,Z496⟩,⟨Z1410,(R (R Z5752 u126 126) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z6733 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3352,(R Z7671 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z601,(R Z5186 u127 127),Z601,Z601⟩,⟨(R u29 Z1567 29),Z6024,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z6971 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z969 84),(R Z5497 u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1956,(R Z6340 u80 80),Z1956,Z1956⟩,⟨(R Z2786 u126 126),Z7212,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z343,Z4917,Z343,Z343⟩,⟨(R u29 Z1255 29),(R Z5648 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7465 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z519,(R Z5049 u126 126),Z519,Z519⟩,⟨(R u84 Z1450 84),(R Z5824 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z6777,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7797,Z3456,Z3456⟩⟩,⟨⟨Z693,Z5242,Z693,Z693⟩,⟨(R (R Z1655 u80 80) u128 128),Z6090,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),Z7014,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5531 u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1989,(R Z6404 u88 88),Z1989,Z1989⟩,⟨Z2844,(R Z7300 u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z363 8),Z4959,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1347,(R (R Z5685 u103 103) u126 126),Z1347,Z1347⟩,⟨Z2235,Z6604,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7539,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z560,(R Z5101 u127 127),Z560,Z560⟩,⟨(R u93 Z1491 93),(R Z5864 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6861,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3527⟩,⟨⟨Z746,Z5279,Z746,Z746⟩,⟨(R u100 Z1749 100),Z6148,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2556 113),(R Z7069 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4070,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z791 8),(R Z5309 u127 127),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u100 Z1854 100),Z6244,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2615 113),(R Z7115 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,(R Z4548 u126 126),Z244,Z244⟩,⟨Z1146,(R Z5580 u127 127),Z1146,Z1146⟩,⟨(R u45 Z2090 45),(R Z6456 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2933 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4997,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5730 u103 103) u126 126),Z1383,Z1383⟩,⟨(R u100 Z2273 100),Z6701,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 Z3279 64),(R Z7647 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z583,Z5160,Z583,Z583⟩,⟨(R u93 Z1528 93),Z5994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2453,(R Z6936 u80 80),Z2453,Z2453⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4154,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z921 84),(R Z5453 u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u45 Z1873 45),(R (R Z6302 u80 80) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z7170,Z2750,Z2750⟩⟩,⟨⟨(R Z297 u72 72),(R Z4714 u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1197 u88 88),(R Z5625 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨Z3018,(R (R Z7432 u80 80) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z502,(R Z5029 u103 103),Z502,Z502⟩,⟨(R u60 Z1417 60),(R (R Z5795 u103 103) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z6741,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R Z7680 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z616 u80 80),Z5213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6044 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z6976 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4318,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1019 84),(R Z5504 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1963,(R Z6344 u80 80),Z1963,Z1963⟩,⟨Z2797,Z7245,Z2797,Z2797⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4923,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z6564,Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R Z7477 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z533,(R (R Z5056 u126 126) u127 127),Z533,Z533⟩,⟨(R Z1462 u124 124),(R (R Z5833 u103 103) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),(R Z6786 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7810,Z3463,Z3463⟩⟩,⟨⟨Z714,(R Z5250 u103 103),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6110 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z7029,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4462 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5538,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2001,Z6414,Z2001,Z2001⟩,⟨Z2853,Z7326,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z367 8),Z4967,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1353,Z5693,Z1353,Z1353⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,⟨(R u64 Z3171 64),Z7544,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z564,Z5116,Z564,Z564⟩,⟨(R u93 Z1495 93),Z5883,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6886 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3536⟩,⟨⟨Z767,(R Z5284 u127 127),Z767,Z767⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z7073 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z797 8),Z5426,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u100 Z1858 100),Z6256,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2651 u20 20) u36 36),Z7125,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4616 u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1151,Z5593,Z1151,Z1151⟩,⟨(R u109 Z2128 109),(R Z6466 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),(R Z7409 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z472,Z5003,Z472,Z472⟩,⟨Z1395,(R Z5737 u127 127),Z1395,Z1395⟩,⟨Z2281,(R Z6716 u80 80),Z2281,Z2281⟩,⟨Z3319,(R Z7660 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z588,(R (R Z5170 u103 103) u126 126),Z588,Z588⟩,⟨(R u93 Z1534 93),Z6006,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,(R Z6941 u80 80),Z2472,Z2472⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z5462 u126 126),Z936,Z936⟩,⟨Z1924,(R Z6314 u80 80),Z1924,Z1924⟩,⟨Z2772,(R (R Z7190 u80 80) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4732 u126 126) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),(R (R Z5631 u103 103) u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R Z7445 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z507,(R (R Z5035 u103 103) u127 127),Z507,Z507⟩,⟨(R u60 Z1426 60),(R Z5805 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),(R Z6752 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z7710,Z3432,Z3432⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5227 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6993,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4392 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),Z5516,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u127 127),Z7281,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z355 8),Z4932,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1315,(R Z5662 u127 127),Z1315,Z1315⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R Z7486 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z544,(R Z5065 u103 103),Z544,Z544⟩,⟨(R u29 Z1483 29),(R Z5848 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6803,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,Z7821,Z3488,Z3488⟩⟩,⟨⟨(R Z718 u80 80),(R Z5256 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z7045,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4492,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1096,(R Z5559 u103 103),Z1096,Z1096⟩,⟨(R u8 Z2034 8),Z6424,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2859,(R Z7336 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z371 8),Z4972,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1357,(R Z5700 u126 126),Z1357,Z1357⟩,⟨Z2243,Z6644,Z2243,Z2243⟩,⟨(R u64 Z3266 64),(R Z7575 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z568,(R Z5125 u126 126),Z568,Z568⟩,⟨(R u93 Z1499 93),Z5958,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R Z6902 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3543⟩,⟨⟨(R Z773 u80 80),(R Z5288 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1799 100),Z6184,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2587 49),(R Z7077 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4118 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1862 100),Z6272,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2666 100),Z7147,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z283,(R (R Z4648 u103 103) u127 127),Z283,Z283⟩,⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z2150,(R Z6474 u88 88),Z2150,Z2150⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7423 u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z488,Z5008,Z488,Z488⟩,⟨Z1406,(R Z5745 u126 126),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6726,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R Z7664 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z594,(R Z5181 u126 126),Z594,Z594⟩,⟨(R u29 Z1557 29),Z6016,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6954,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R Z5480 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1942,(R Z6322 u80 80),Z1942,Z1942⟩,⟨(R Z2782 u126 126),(R Z7197 u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z315,Z4910,Z315,Z315⟩,⟨(R u8 Z1215 8),(R Z5641 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2182,Z6534,Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R Z7457 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z511,Z5042,Z511,Z511⟩,⟨(R u84 Z1441 84),(R Z5813 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),(R Z6764 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7776,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5231,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1625 64),Z6070,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2518 113),Z7010,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4418 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5524 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7296 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z359 8),Z4952,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1328,(R Z5679 u127 127),Z1328,Z1328⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7509 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z550,(R Z5072 u127 127),Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z5856 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R Z6824 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,Z7840,Z3498,Z3498⟩⟩,⟨⟨Z722,Z5264,Z722,Z722⟩,⟨(R Z1733 u36 36),Z6134,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2552 113),Z7064,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3795⟩⟩,⟨⟨⟨Z194,(R Z4512 u127 127),Z194,Z194⟩,⟨Z1108,(R (R Z5564 u103 103) u126 126),Z1108,Z1108⟩,⟨(R u8 Z2046 8),Z6432,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2872,Z7373,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z377 8),(R Z4978 u127 127),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1362,(R (R Z5707 u126 126) u127 127),Z1362,Z1362⟩,⟨Z2249,Z6660,Z2249,Z2249⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7616,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z573,Z5132,Z573,Z573⟩,⟨(R u29 Z1503 29),Z5974,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),(R Z6917 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3569⟩,⟨⟨(R u8 Z782 8),(R Z5297 u127 127),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u100 Z1846 100),Z6196,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2591 49),(R Z7083 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23323 ok23323)
