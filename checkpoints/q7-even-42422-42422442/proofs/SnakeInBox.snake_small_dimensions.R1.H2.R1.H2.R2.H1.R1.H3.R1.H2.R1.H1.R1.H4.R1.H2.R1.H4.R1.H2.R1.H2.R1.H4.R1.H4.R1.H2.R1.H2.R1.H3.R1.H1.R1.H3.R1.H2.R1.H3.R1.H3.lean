import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 26941189365801) (lf 136351119769646) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078755400) (lf 9298239976024551850036) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 1062939681945911332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 810740302842593320) (lf 42334217805837) (lf 42334217805837)) (node (lf 532535) (lf 138552693194836) (lf 532535) (lf 532535)) (node (lf 778333) (lf 138004682096667) (lf 778333) (lf 778333)) (node (lf 136905641205973) (lf 9002947953457562779696) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 122058542596238) (lf 1080969474624847936) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114325175) (lf 8855220874082240544808) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1130537658029604902) (lf 1892547) (lf 1892547)) (lf 2072701)) (node (node (lf 97318121808009) (lf 1144046257687216240) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 9150449846254446313516) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 1071953477465129008) (lf 132506789388489) (lf 132506789388489)) (lf 3162439))) (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 109963377180726) (lf 132503030849705) (lf 132503030849705)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 1107982275423682608) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1215997189164187654) (lf 94568939372588) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499739) (lf 139654889193596) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 1130481581190922252) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 8560226107782356140102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274378863047984037892) (lf 1117002666804314179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7527172394363048755240) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130538759554515012) (lf 7315693605) (lf 7315693605)) (lf 1148555359906676926)) (node (node (lf 15772016811) (lf 112160655638556) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9298276000423524368428) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 675618018826502156) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 7986667591) (lf 9298276011418640646208) (lf 7986667591) (lf 7986667591)) (node (lf 132506789224625) (lf 107763145932836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065187498) (lf 9297969746852769595420) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 140204310192311) (lf 134156257230956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 116561319460942) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 8855392010868080934952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167)) (lf 3522845)) (node (node (lf 130304007577741) (lf 11274928168) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 8855355985369596788782) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 90169349013516) (lf 139104127639725) (lf 139104127639725)) (lf 3228009))) (node (node (node (lf 110512261111941) (lf 17046986878) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098981675319459988) (lf 123158993305676) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120885333) (lf 9150548943038434689100) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867093) (lf 127554489745446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 237595) (lf 864791194952532022) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 1080949679992717340) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 138001998069830) (lf 1843297) (lf 1843297)) (lf 991349)) (node (node (lf 8486322021408760414342) (lf 1117009268907638868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 783720898397323308) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 96766956470320) (lf 16577781927) (lf 16577781927)) (lf 3326257)) (node (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 7822284277342989189172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 8560226075896518934540) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211639)))) (node (node (node (node (lf 1138821) (lf 11275624488) (lf 1138821) (lf 1138821)) (node (lf 62125695688745) (lf 105565196386356) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 9298023804341949300790) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 1098986071150985284) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835723) (lf 918826693899681832) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362510377) (lf 136353804124246) (lf 4362510377) (lf 4362510377)) (node (lf 1827037) (lf 16845553800) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 130853695766576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075613) (lf 1135012670153392192) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 7822230227550390878248) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130512369932877872) (lf 1925283) (lf 1925283)) (lf 1139548161054703836)) (node (node (lf 792726454291169416) (lf 1144050655733727352) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1044949476249747652) (lf 900814488709169196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474212521) (lf 13154451524) (lf 128108474212521) (lf 128108474212521)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607917) (lf 117659958689846) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470319301) (lf 954868679756595264) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577312605488510795824) (lf 13959872592) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667109314694) (lf 1116987276527599660) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 7379472334386467536924) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 129755660517446) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119098552453) (lf 1144024269602144328) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 9150485872852442087464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1130533262130511942) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 7527091332868290822190) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8707502790911056789516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 112163608428616) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 1080973869248528456) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367919390896) (lf 129753378816036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954862087519248530) (lf 918841538447507508) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389140541) (lf 7527136358968959959068) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 16845488142) (lf 1826911) (lf 1826911)) (lf 9372063017957968232630)) (node (node (lf 88859811120685952419553314) (lf 131954482479182) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 8855401018067335692328) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719)) (lf 3260709)) (node (node (lf 6936768500368374268044) (lf 131952670539816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1116988373153202222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 8781397853597086302220) (lf 132507057823917) (lf 132507057823917)) (lf 3309933))) (node (node (node (lf 900812293645844612) (lf 878300893853155356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135801968320663) (lf 139651667968076) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 1117009263874179150) (lf 794711) (lf 794711)) (node (lf 112434676557187077582258228) (lf 7305793455477668479024) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537312397) (lf 1116999922186387510) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 9150539909450900865052) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 138004682424430) (lf 123709958095056) (lf 123709958095056)) (lf 136905708437736)) (node (node (lf 2751782949) (lf 1144030866671910996) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 810742496161595436) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 1228936) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935)) (node (node (lf 131403519221927) (lf 138550008840236) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 900818886755680308) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 1138823) (lf 1138823)) (node (lf 62126769446957) (lf 116560312827956) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430988) (lf 9371846809433940754486) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 1098992668220751952) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1116999921246863400) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120606761) (lf 136354475212896) (lf 8120606761) (lf 8120606761)) (node (lf 1827027) (lf 138001997955142) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 108864805060676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 918844280247222339) (lf 1351843) (lf 1351843)) (node (lf 106115624304816) (lf 7379517376979811090472) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 1130534360165761072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9335178535360133824700)) (node (node (lf 1044931881915957384) (lf 1144052856904466556) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1044949476249747592) (lf 9298077842039919706156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835670185) (lf 1044949471886901328) (lf 136904835670185) (lf 136904835670185)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 13691543628) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564880044) (lf 138550679928886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364932) (lf 1144019866924728384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107217) (lf 16375791732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 9371720694350722990108) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130537656284774412) (lf 6241755165) (lf 6241755165)) (node (lf 136905775440087) (lf 8781713142954398154832) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99517413499013) (lf 1080976068271767619) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 8265060171711282511912) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1130531063778312272) (lf 16443613413) (lf 16443613413)) (lf 3195149)) (node (node (lf 90673421238059478307651620) (lf 139648446742556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 864786791201767470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1044916486806503436) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 123158724870216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 8855401035659521736776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913395) (lf 8560081975002093977638) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 1080962874132160564) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 138001998053446) (lf 8523604055) (lf 8523604055)) (lf 2039929)) (node (node (lf 100616656707719) (lf 138551552344142) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 9150593959243499175976) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 16846274670) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 8707709974640019669132) (lf 95669054717996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9298276001523035996206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 96766418878476) (lf 139104127590605) (lf 139104127590605)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 16107044942) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967253) (lf 1135043453861691470) (lf 8120967253) (lf 8120967253)) (node (lf 136905641320661) (lf 107763951239216) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914386137229) (lf 900825483422752832) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 6641602578033813061672) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 16845668388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 16712106216)) (node (node (lf 7046766631) (lf 1135024764781297750) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9150404810258172526636) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 792724803009511462) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506497)) (node (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 9371846808334429126708) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 96766553096206) (lf 69826438291535) (lf 69826438291535)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 12080930868) (lf 1204363) (lf 1204363)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309199059) (lf 8855337980866691924032) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 16375775348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707914) (lf 864785697394393132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 991297) (lf 138554572243056) (lf 991297) (lf 991297)) (node (lf 2056403) (lf 138004682309742) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 114362363281476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351717) (lf 954873077803057219) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7379562412976084877352) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130512371275055172) (lf 7047258181) (lf 7047258181)) (lf 115457101795695841518534718)) (node (node (lf 11745468587) (lf 98966515908636) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1135001672419491884) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 15838806124) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 639043) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 12885540928) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 9371900858127027437632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 91270471270436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 107214061289518) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 7527055294175667142684) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 135253889826896) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113757855906) (lf 1135019267223158860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 1080956277062484008) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1130538760359821392) (lf 16443547813) (lf 16443547813)) (lf 3375389)) (node (node (lf 97318390292645) (lf 100066832859176) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8855337970971087274030) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 6125057699778824273932) (lf 139104396091627) (lf 139104396091627)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319574692) (lf 139651399532616) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553853078) (lf 1135019264605536332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880275) (lf 108862791794726) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 1135006073083625524) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 7822338307344378200092) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 2056340) (lf 1843423) (lf 1843423)) (lf 8121147497)) (node (node (lf 127005875364007) (lf 1080980466318344259) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 9372062974519473537064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 792710509358350348) (lf 16577847527) (lf 16577847527)) (lf 3457325)) (node (node (lf 61026184060967) (lf 109962706092076) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 9150404814656219037748) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 107761535320076) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195253))) (node (node (node (lf 13624270987) (lf 1116999920441557020) (lf 13624270987) (lf 13624270987)) (node (lf 3691421737) (lf 117661971955796) (lf 3691421737) (lf 3691421737)) (node (lf 8120967241) (lf 9150666042126304673878) (lf 8120967241) (lf 8120967241)) (node (lf 134706483601589) (lf 108863462883376) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1826967) (lf 954868685058244672) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 7895981175048344272936) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1130517866820010022) (lf 1876163) (lf 1876163)) (lf 2072827)) (node (node (lf 7046832169) (lf 1117015865977405536) (lf 7046832169) (lf 7046832169)) (node (lf 110514274869385) (lf 7527136367765052981292) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 891809492369981488) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 8781505959783715651726) (lf 116559910174766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 9150539922645040398388) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 130851414065166) (lf 132507192090799) (lf 132507192090799)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 10940022812) (lf 90119) (lf 90119)) (node (lf 35737416622125) (lf 138550143057966) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 7379562420672666271798) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1098968478964940836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 819747502097350696) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8120705079) (lf 139652204838996) (lf 8120705079) (lf 8120705079)) (node (lf 761931) (lf 137998105640972) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 114361021104176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1581213) (lf 1116998271643877440) (lf 1581213) (lf 1581213)) (node (lf 1564847) (lf 7084360464600666636328) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1130538757541249062) (lf 1892515) (lf 1892515)) (lf 14020088513050675216444)) (node (node (lf 128104984289445) (lf 1135043456478969976) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 9298023798844391161900) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 1098975075229401136) (lf 132506789388457) (lf 132506789388457)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 13087719478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607919) (lf 112162400469046) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 11812388912) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961593105863866925062) (lf 1008900885470511148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516147) (lf 7379454319987958022172) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 137998642544652) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 8707800060372300988486) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414891845003001860) (lf 1117002671837872200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 16845930564) (lf 7852564549) (lf 7852564549)) (lf 9408965512754617893054)) (node (node (lf 15771984011) (lf 10469621788) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 9372062976718496792620) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 6051171644292049518604) (lf 15906726091) (lf 15906726091)) (lf 3490139))) (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 136352327729216) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 9372081002112122585152) (lf 65426781003847) (lf 65426781003847)) (node (lf 1085498367919587536) (lf 108862657576996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283269) (lf 819754099167117364) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 7084369465202851627036) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1130534357884059662) (lf 16980353229) (lf 16980353229)) (node (lf 135805189939383) (lf 135255768875116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 117653516173379) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 9150539916047970631720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567)) (lf 3178789)) (node (node (lf 103915460010125) (lf 116559507521576) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9150503890549486485550) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7305658327697637818380) (lf 130307900154029) (lf 130307900154029)) (lf 3309929))) (node (node (node (lf 92368171745412) (lf 17046683715) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 712789) (lf 9150666036628746534988) (lf 712789) (lf 712789)) (node (lf 68727597867061) (lf 129753513033766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 878307492667850806) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1116978477548552220) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 138002669158480) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 991337)) (node (node (lf 8486322024707295297670) (lf 1135023665269669972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 9371729710346070769708) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 130851816931438) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 8265006135112823734324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007367613317292) (lf 8707800028486463782924) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898653896) (lf 900819986267308086) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788374702) (lf 13154549828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 95118293049477) (lf 954870334661230632) (lf 95118293049477) (lf 95118293049477)) (node (lf 532533) (lf 138552827412566) (lf 532533) (lf 532533)) (node (lf 1810643) (lf 137999850471462) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 134152230699056) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958556) (lf 1135012667535679552) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702576) (lf 8264952085320225423400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 1130517867491098672) (lf 1990851) (lf 1990851)) (lf 1139548161054703804)) (node (node (lf 1044931881915957412) (lf 1144050653250650179) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 936859236700815496) (lf 9298059827641410191404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803273) (lf 936857583271673926) (lf 136905372803273) (lf 136905372803273)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 13423108168) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607913) (lf 123157516910646) (lf 132504104607913) (lf 132504104607913)) (node (lf 117112149942421) (lf 1080969471202017344) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488242360368) (lf 15570485352) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 1116999921515298860) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 7527046286976412385308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 1130531059214909452) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 134153707094086) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905692598437) (lf 112155421147203) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 9298059825442386935848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 59926672416805) (lf 131951865233436) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 9297978763947629002798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 747678911399510028) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 7852171301) (lf 13422411848) (lf 7852171301) (lf 7852171301)) (node (lf 135804653068487) (lf 1117002666804363336) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367650955440) (lf 130852890460196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087049461892) (lf 98961281540148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 864776895597117468) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 16845553812) (lf 6510338135) (lf 6510338135)) (lf 9150697582724241866934)) (node (node (lf 88859811084653856798556166) (lf 136347495546947) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9150548923247225389096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 16846258284) (lf 7986798663) (lf 7986798663)) (lf 3309861)) (node (node (lf 8707709976289488486564) (lf 136350717116456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1135002771931119662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 91268860657676) (lf 139104396091597) (lf 139104396091597)) (lf 3342701))) (node (node (node (lf 109962438189190) (lf 878301993364799516) (lf 109962438189190) (lf 109962438189190)) (node (lf 855784546461073558) (lf 14227767374) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 712777) (lf 1080981565829988430) (lf 712777) (lf 712777)) (node (lf 112434528969722038816768052) (lf 7674728336952530599984) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14832345237) (lf 1135007172595253302) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 9298113862040845713436) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 138005085077620) (lf 843877) (lf 843877)) (lf 16712122612)) (node (node (lf 57727112241189) (lf 1080981565829988419) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 7822230229749414133804) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 747687707224096804) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375425)) (node (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 7822320306140008218676) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 129751768203276) (lf 62129856700463) (lf 62129856700463)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 62126769446953) (lf 117659824472116) (lf 62126769446953) (lf 62126769446953)) (node (lf 131956429430984) (lf 9298239977124063477814) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 13959856208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907278172292) (lf 1134999476013858856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 991285) (lf 138553498501216) (lf 991285) (lf 991285)) (node (lf 1827019) (lf 138002669043792) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 8560226106682844512324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7822239234749645635624) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130537658700693552) (lf 1876069) (lf 1876069)) (lf 14093884496544902529118)) (node (node (lf 1044931881915941000) (lf 92369446043676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249731208) (lf 9371864818334892130348) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 1062963870396416080) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 13690830915) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880040) (lf 139650191573046) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 990909030104334484) (lf 7896161332227578953792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107185) (lf 16510009462) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 6641611578635998052380) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130538755796418572) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440055) (lf 129756331606096) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229502117) (lf 1080976073842098252) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 8855355982071061905448) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 90673421184014633310388236) (lf 94569274638376) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114897932) (lf 9298023799943902789678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1062930885316018188) (lf 62129722466349) (lf 62129722466349)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 9372026963314640552008) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577896691) (lf 8707655927592038826022) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 1116991674574110772) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9371810766343270563868) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 138002669142096) (lf 8523604047) (lf 8523604047)) (lf 8121147509)) (node (node (lf 127005875314855) (lf 139651063988302) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 9150666016837537234984) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 7084369478396991160372) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 7305793435686459179020) (lf 139104127590573) (lf 139104127590573)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 918841536836894748) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 16643981390) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794709) (lf 1144052852273938510) (lf 794709) (lf 794709)) (node (lf 136905641320629) (lf 8560181059691454447664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 990895282651824268) (lf 918841539252813888) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341871) (lf 7084324435803647606824) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130500274633703462) (lf 1892581) (lf 1892581)) (lf 2056315)) (node (node (lf 3288670245) (lf 1135024762163740739) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 9297978762848117375020) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 1044926382142717990) (lf 136905372803303) (lf 136905372803303)) (lf 3522881)) (node (node (lf 7010555477762724118670) (lf 109962840309806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 918833285265195060) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 108861181181966) (lf 69826438291503) (lf 69826438291503)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 12080144436) (lf 1335435) (lf 1335435)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 11007082532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 878307491996762156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 991273) (lf 139654083887216) (lf 991273) (lf 991273)) (node (lf 2056395) (lf 138005084962932) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 954873085252239432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8855301938875533361192) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (lf 1148555360443678942)) (node (node (lf 11611234443) (lf 100066027552796) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1144008871808450604) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 15973023854) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 1597518) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653250196) (lf 8855401031261475225664) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057856721) (lf 8560081973902582349860) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283283) (lf 1080959579020197934) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 783712102304301084) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1130500273023090702) (lf 15101304989) (lf 15101304989)) (node (lf 135805995245751) (lf 134155988795496) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412490009117514285188) (lf 1135019269370642508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 1116985074618318888) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 13959299099) (lf 15369543845) (lf 15369543845)) (lf 3391773)) (node (node (lf 130303739125925) (lf 105564391079976) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 9371846805035894243374) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 7305649320498383061004) (lf 132507057873101) (lf 132507057873101)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319574676) (lf 13690847308) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 1144026463994495052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 8560226090190170095654) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 1135006070465912884) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 137999850586150) (lf 17114587351) (lf 17114587351)) (lf 991351)) (node (node (lf 6715398561535624495238) (lf 1080980471888609364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 882782501905924108) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 9297978767246163886132) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 8560181039900245147660) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3228021))) (node (node (node (lf 909820592747806859) (lf 1135014318951071772) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 450613) (lf 123159530176596) (lf 450613) (lf 450613)) (node (lf 794697) (lf 9298276023513268551766) (lf 794697) (lf 794697)) (node (lf 139104933028069) (lf 8560226095687728234544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1564815) (lf 963875884313002048) (lf 1564815) (lf 1564815)) (node (lf 17114341567) (lf 7379481348182792060968) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1130531060959739942) (lf 1876131) (lf 1876131)) (lf 2089211)) (node (node (lf 92919941079177) (lf 1117024657037197379) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 864785691690139692) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 936845488643768368) (lf 136904835915945) (lf 136904835915945)) (lf 3227973)) (node (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396644407632502292552) (lf 9298113875234985246772) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735783) (lf 96767090786352) (lf 140203907735783) (lf 140203907735783)) (lf 3408255))))) (node (node (node (node (node (lf 548871) (lf 10469531676) (lf 548871) (lf 548871)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 8855301946572114755638) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 891820488291565636) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95118293049483) (lf 864783498371137576) (lf 95118293049483) (lf 95118293049483)) (node (lf 450601) (lf 123159664394326) (lf 450601) (lf 450601)) (node (lf 778315) (lf 137998239858702) (lf 778315) (lf 778315)) (node (lf 136905641074869) (lf 127555160834096) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1843357) (lf 1116998268757762112) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 16845684774) (lf 1990891) (lf 1990891)) (lf 14020088513050138345532)) (node (node (lf 128104447385737) (lf 1135043453861691459) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9371810775139363586092) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 11812274224) (lf 136904835899593) (lf 136904835899593)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766697) (lf 12214452278) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933445) (lf 9298077853035035983936) (lf 5704933445) (lf 5704933445)) (node (lf 62129454063665) (lf 13154566212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 1080958479508570156) (lf 11745222795) (lf 11745222795)) (node (lf 516139) (lf 7895963154052764991516) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 114362497499206) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414894044026257412) (lf 1135017065582231619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7896107275837910876200) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1130517868967493702) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 7527082325669036064814) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 6124958620587021942796) (lf 16040943819) (lf 16040943819)) (lf 3539291))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 138551351017536) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 918844280381472840) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 114360215797796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810733704834072708) (lf 864790095440904244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575917) (lf 9297978754052024352796) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1130537656418992142) (lf 14832738461) (lf 14832738461)) (node (lf 9372063017957968363734) (lf 134156391448686) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724199943) (lf 117660831105102) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 9298113868637915480104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9371864819434403758126) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 7674593209172499939340) (lf 139104396091621) (lf 139104396091621)) (lf 3195245))) (node (node (node (lf 109960357789828) (lf 17047249022) (lf 109960357789828) (lf 109960357789828)) (node (lf 7986405415) (lf 136353133035596) (lf 7986405415) (lf 7986405415)) (node (lf 6510272585) (lf 9298276018015710412876) (lf 6510272585) (lf 6510272585)) (node (lf 66528305913909) (lf 130853024677926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072875734867994) (lf 963870386754863158) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 16980091053) (lf 1134992876326469660) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 138004279771240) (lf 15101321425) (lf 15101321425)) (lf 136905775554793)) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 7084360466799689891884) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1212552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 105015240155303) (lf 131952938975276) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 9150449850652492824628) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999)) (lf 3277175)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 112162266251316) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329734856) (lf 8855337975369133785142) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788341934) (lf 1044943975134068806) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112710479093893) (lf 1008913530189774888) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120705077) (lf 139652339056726) (lf 8120705077) (lf 8120705077)) (node (lf 1810635) (lf 138000521560112) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 7674737355146901635140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 9150395800859894513704) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 1130531061630828592) (lf 1990819) (lf 1990819)) (lf 1139548161054572732)) (node (node (lf 8560081976655523119240) (lf 1144050657881211000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 918828887218683948) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 1044943974328762438) (lf 136905372803241) (lf 136905372803241)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 10000343173) (lf 10000343173)) (node (lf 864788446912544936) (lf 131953610063926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 1116998268757852224) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312604388730732592) (lf 15838920812) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 774704903049543708) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1130533258238197772) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672215) (lf 8707908152260916215888) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 112163272900684) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 9371846801737359360040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130538759688732742) (lf 15638241477) (lf 15638241477)) (lf 3514795)) (node (node (lf 59926672416781) (lf 136349911810076) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 9371765740242601426990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 882786900220870668) (lf 68726792478797) (lf 68726792478797)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 116561655005256) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 1144024264971239496) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 134151425392676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230220957683957892) (lf 954862087988478004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 7822284264148849655836) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 137999850569766) (lf 6510338127) (lf 6510338127)) (lf 9372063017957162926262)) (node (node (lf 88859811120682653817520134) (lf 136352529055822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9371909852132142661672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631)) (lf 3326245)) (node (node (lf 8707655931444491223180) (lf 138549740404776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1144009971320078382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 7231916387398939181068) (lf 139104396091565) (lf 139104396091565)) (lf 3285391))) (node (node (node (lf 109962438189188) (lf 864780749122306076) (lf 109962438189188) (lf 109962438189188)) (node (lf 1107989974220161190) (lf 14362001486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 991319) (lf 1117010363385823310) (lf 991319) (lf 991319)) (node (lf 112434676557187076642734132) (lf 8560172052492199690288) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12684861581) (lf 1135014320695902262) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 9298239962830412316700) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 138005219295350) (lf 942181) (lf 942181)) (lf 136905708437736)) (node (node (lf 3288670247) (lf 1117010363385823267) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 8264952087519248678956) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 792723703497883684) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193)) (node (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 7896107282434980642868) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 10067492878) (lf 69826438324303) (lf 69826438324303)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 11216124826914795126824) (lf 123157382692916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 7527172407557188288576) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 15570468968) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918820095354028164) (lf 783720904101576748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 532521) (lf 139653010145376) (lf 532521) (lf 532521)) (node (lf 2056415) (lf 138004279656552) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 8707800059272789360708) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1400995) (lf 109956397858883) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 8855256902879259574312) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130538758212337712) (lf 7315726437) (lf 7315726437)) (lf 14093884496544902398014)) (node (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1080958476085739564) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 13959757904) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 13691805772) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475564863656) (lf 109964048269376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098999269653364884) (lf 9150539929242110165056) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192074449) (lf 6494001601647080685604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 945853788350218387) (lf 864786796906020910) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 6715398554930970476572) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 16845471756) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 130855843250256) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229436549) (lf 1117004865827602499) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 9150503887250951602216) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1130534362313244752) (lf 15906676901) (lf 15906676901)) (lf 3293453)) (node (node (lf 90673421238059478307651596) (lf 95668786282536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 900815588220796974) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1071938084570775564) (lf 68726792233005) (lf 68726792233005)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 136352864600136) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1080976068271784012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662547) (lf 96768163708966) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 1116991671687995444) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 9298059818845317169180) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 138004548190316) (lf 15101321431) (lf 15101321431)) (lf 8121147509)) (node (node (lf 127004935774343) (lf 963886874261880899) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 9298239969427482083368) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 16846340214) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 7379517383576880857140) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307497500845) (lf 8560172032700990390284) (lf 130307497500845) (lf 130307497500845)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 954870333855924252) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 16912449614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696393) (lf 9150548947436481200212) (lf 696393) (lf 696393)) (node (lf 139104664576213) (lf 8707755012281399296048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237135) (lf 105558351282211) (lf 1237135) (lf 1237135)) (node (lf 12953575607) (lf 7379472340983537303592) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349)) (lf 1024123)) (node (node (lf 57727649128485) (lf 1135024766928781398) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 9371765739143089799212) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 11141185574) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 8781505959783715651750) (lf 112161863598126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 7822338320538517733428) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 8707800029585975410702) (lf 69826438094895) (lf 69826438094895)) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 13087703092) (lf 1597579) (lf 1597579)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 792724803949035558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918828892453707908) (lf 900827139401121836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516157) (lf 138555109113976) (lf 516157) (lf 516157)) (node (lf 1126021967398977738) (lf 138005219180662) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511255) (lf 129755526299716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 24741763391493) (lf 1080973869248479299) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630403) (lf 9150449844055423057960) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130533261996294212) (lf 7852630117) (lf 7852630117)) (lf 1148555360443678910)) (node (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 9150539918246993887276) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 16375677044) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293521))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 96768029491236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626117) (lf 1116988376039227438) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 9150368772665060474908) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1130511268139532302) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 135255500439656) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526037914533249156) (lf 1144026468625399884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 7896161319033439420456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 16846028880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473693)) (node (node (lf 97318390243469) (lf 109962437656616) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 918829986730311726) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 8707601870102859120652) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 116561923440716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510272597) (lf 9150539935839179931724) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056519836713138) (lf 8707800042780114944038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 1144013272338382900) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 9371864809538799108124) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 138000521674800) (lf 1827031) (lf 1827031)) (lf 8121131113)) (node (node (lf 8486322024707362447522) (lf 1117009266760155220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 6715398563727063498796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 891789701160681484) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 61026049777679) (lf 11543363628) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 7379562419573154644020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 8707754992490189996044) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277173))) (node (node (node (lf 1155085) (lf 1144021518205829148) (lf 1155085) (lf 1155085)) (node (lf 8120623157) (lf 131955623329876) (lf 8120623157) (lf 8120623157)) (node (lf 991329) (lf 9150666047623862812768) (lf 991329) (lf 991329)) (node (lf 139104933028053) (lf 8707800048277673082928) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1826959) (lf 963877535526600768) (lf 1826959) (lf 1826959)) (node (lf 12819292335) (lf 7527055300772736909352) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130533259983028262) (lf 1925351) (lf 1925351)) (lf 2056435)) (node (node (lf 97318121824393) (lf 1135039058432458864) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 1044931879700856880) (lf 128108608430249) (lf 128108608430249)) (lf 3260741)) (node (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220488) (lf 9298122882434240004148) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058031) (lf 114359276830800) (lf 132507192058031) (lf 132507192058031)) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 100067638165556) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353741) (lf 9150449851752004452406) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 1044942875622441028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112710479093899) (lf 900827139132686376) (lf 112710479093899) (lf 112710479093899)) (node (lf 991287) (lf 131955757547606) (lf 991287) (lf 991287)) (node (lf 104576584825608356753915930) (lf 16845537416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 129754184122416) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843393) (lf 1116999922857476160) (lf 1843393) (lf 1843393)) (node (lf 2089151) (lf 7527082322370501181480) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 1130511270421233712) (lf 1925315) (lf 1925315)) (lf 114852565098911132447113276)) (node (node (lf 128104984289417) (lf 1135043458626453624) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 7527172396562072010796) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 936856483760046148) (lf 136904835899561) (lf 136904835899561)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833321) (lf 116560447045686) (lf 132503030833321) (lf 132503030833321)) (node (lf 7852433477) (lf 9371864829330008408128) (lf 7852433477) (lf 7852433477)) (node (lf 13577312605488510992464) (lf 13288783942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222791) (lf 1080971124496269356) (lf 11745222791) (lf 11745222791)) (node (lf 516123) (lf 7084324429206577840156) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1130500272888872972) (lf 6510321693) (lf 6510321693)) (node (lf 136905775538391) (lf 127556637229126) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 8855337967672552390696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9297969756748374245422) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7305550241306580729868) (lf 16040943787) (lf 16040943787)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 139650862661696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 8855355999663247949896) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 127554355527716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 954848892909928580) (lf 900818886352986164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575901) (lf 7379562406379015110684) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 1130538755930636302) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957968363702) (lf 135256305746036) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88858040197222780681601030) (lf 131948912164931) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 8265105207707556298792) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751)) (lf 3227941)) (node (node (lf 130303739076749) (lf 123156577386536) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1080959575597367342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 8707610877302113878028) (lf 132507057823949) (lf 132507057823949)) (lf 3260781))) (node (node (node (lf 900812293645844612) (lf 774708756574732316) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135801968418967) (lf 138552156323916) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967255) (lf 9372081008709192351820) (lf 8120967255) (lf 8120967255)) (node (lf 68727329169461) (lf 134151559610406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 1116992774085738550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 1144000075715428380) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 138004548206700) (lf 15101305041) (lf 15101305041)) (lf 136905708437736)) (node (node (lf 26940786663461) (lf 1144030862041055299) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 7379508371979579588652) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 96767090688048) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 97318524477583) (lf 136350985551916) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 7527172400960118521908) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 114358605185036) (lf 69826572574799) (lf 69826572574799)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 12080234548) (lf 62125695672361) (lf 62125695672361)) (node (lf 131955422757064) (lf 9298059833138968330294) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144045712696983726) (lf 13288767558) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 1116985077504344104) (lf 112711552835717) (lf 112711552835717)) (node (lf 434217) (lf 131956428636256) (lf 434217) (lf 434217)) (node (lf 2056413) (lf 138001863737412) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 8560181070686570725444) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 12953559217) (lf 7084369471799921393704) (lf 12953559217) (lf 12953559217)) (node (lf 1597603) (lf 1130533260654116912) (lf 1597603) (lf 1597603)) (lf 1139548160517701820)) (node (node (lf 1044928033423917192) (lf 1144052854756982908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 9150503889449974857772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789159081) (lf 13288669254) (lf 132506789159081) (lf 132506789159081)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 1080961229026328744) (lf 136351656640566) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510330671253) (lf 1135012667535769664) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 15973138542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1130534357749841932) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 127557308317776) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 918826688195428392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 16845946950) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 7527136368864564609070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 891794099475628044) (lf 68727060930637) (lf 68727060930637)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573477) (lf 117661166649416) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 9150539933640156676168) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 7231916401692590342182) (lf 1990771) (lf 1990771))) (node (node (lf 954862087519248516) (lf 954870335466537012) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 9150449837458353291292) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 138000521658416) (lf 8523620447) (lf 8523620447)) (lf 9372058511608756486326)) (node (node (lf 100617059377319) (lf 138549404860494) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 8855446054063609479208) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 8707709976289488486540) (lf 139649252048936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 9372026949020989390894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 9002803818478277361676) (lf 132507057627309) (lf 132507057627309)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 878307490923020316) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161174) (lf 15033172046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256201) (lf 1117024657037197390) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028083) (lf 8707746005082144538672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832345229) (lf 1144014371850010678) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 9298275991627431346204) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 2056342) (lf 942183) (lf 942183)) (lf 16712122600)) (node (node (lf 57727649128487) (lf 1117010363385823299) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 11006967844) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473729)) (node (node (lf 131403384971407) (lf 100067235512366) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434569) (lf 9298059832039456702516) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324271) (lf 91268994875406) (lf 69826438324271) (lf 69826438324271)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333678120) (lf 131953475846196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150867) (lf 900825483825446976) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 15838904428) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120705065) (lf 136355548954736) (lf 8120705065) (lf 8120705065)) (node (lf 1728715) (lf 138004548092012) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 8781587035567761784900) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 109964249645128) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 16845766704) (lf 7852597349) (lf 7852597349)) (lf 14093884496544365527102)) (node (node (lf 3154485291) (lf 95667980976156) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1116987273641574444) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 15570370664) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1335374) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9298113881832055013440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192074417) (lf 8560036937906308562980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339626131) (lf 95668451000366) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7084333436405832597532) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 137998776778766) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421719) (lf 134154378182736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641602578041397330052) (lf 1117004870861127756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 954855485617061928) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1130537660848177232) (lf 16443547845) (lf 16443547845)) (lf 3244303)) (node (node (lf 90673421238059478307602444) (lf 98967321215016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323595) (lf 7822320302841473335342) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 10067476492) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (node (lf 846776247694688404) (lf 138551887888456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108003719927611542) (lf 1117004865827618892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 1116999922052169780) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 918820091125661724) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 138005219278966) (lf 17114603743) (lf 17114603743)) (lf 8121147497)) (node (node (lf 100617059360903) (lf 963886881576763476) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 9372026945722454507560) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 81373256810508) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 26941189316623) (lf 105564659515436) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 7822239241346715402292) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 8707745985290935238668) (lf 139104127393965) (lf 139104127393965)) (lf 3178869))) (node (node (node (lf 11476787339) (lf 1080971123422527516) (lf 11476787339) (lf 11476787339)) (node (lf 4362526773) (lf 17046683726) (lf 4362526773) (lf 4362526773)) (node (lf 991317) (lf 9372062998708729348180) (lf 991317) (lf 991317)) (node (lf 139104664576181) (lf 9002902917461288992816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1564823) (lf 107215269249088) (lf 1564823) (lf 1564823)) (node (lf 12953575599) (lf 7822194198753371848744) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130512369261789222) (lf 1990885) (lf 1990885)) (lf 1040507)) (node (node (lf 7046766629) (lf 1144031966183538774) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 7379562415175108132908) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 882802293115224112) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)) (node (node (lf 8781442908838841073806) (lf 11677581358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8265060178308352278580) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 114358739402766) (lf 140203907735787) (lf 140203907735787)) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (node (lf 106114751783081) (lf 105565330604086) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 11141300262) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 139654620758136) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 2056328) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 134153572876356) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274414894044227608610) (lf 1080973874818842696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 9298023796645367906344) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637)) (lf 1148555360443547838)) (node (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 8855446056262632734764) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 666610819571761164) (lf 7449976939) (lf 7449976939)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 5839151175) (lf 9372026958916594040896) (lf 5839151175) (lf 5839151175)) (node (lf 132507057660081) (lf 8707745998485074772004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670533) (lf 1116999921649516590) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 9371729701549977747484) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323383) (lf 130857722298476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 116553870327875) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 8265096200508301541416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 130304007577765) (lf 112161460944936) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 7822338317239982850094) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 8781388846397831544844) (lf 139104127639757) (lf 139104127639757)) (lf 3211625))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857884217955877012) (lf 117661435084876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 9298113888429124780108) (lf 5839167561) (lf 5839167561)) (node (lf 2007157) (lf 114360350015526) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 1144021519816441908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 954848888547295260) (lf 12685058205) (lf 12685058205)) (node (lf 2089183) (lf 138001863852100) (lf 2089183) (lf 2089183)) (lf 8121131113)) (node (node (lf 8486285992611741450374) (lf 1117009263874179139) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 7084333445201925619756) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9396355084) (lf 16577781959) (lf 16577781959)) (lf 3244337)) (node (node (lf 91277957943850287122169894) (lf 116559775957036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 7527136372163099492404) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9298240007368015970476) (lf 108861046964236) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309941))) (node (node (node (lf 42333143932939) (lf 774711505823563816) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362526761) (lf 136353669906516) (lf 4362526761) (lf 4362526761)) (node (lf 991305) (lf 9298276037806919712880) (lf 991305) (lf 991305)) (node (lf 139104933028021) (lf 8781587024572645507120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966513807) (lf 1008911880586788928) (lf 14966513807) (lf 14966513807)) (node (lf 1564855) (lf 7895990182247599030312) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1130534359494672422) (lf 1990887) (lf 1990887)) (lf 2056427)) (node (node (lf 128104447402121) (lf 1135039060579942512) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8265006130714777223212) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1062946278210371632) (lf 136905372803301) (lf 136905372803301)) (lf 3293509)) (node (node (lf 1450033) (lf 131953073193006) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 9150593965840568942644) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735727) (lf 1228948) (lf 140203907735727) (lf 140203907735727)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c2b550298b461272803c6210ad5112e2259006a04f0c7402c844f06b5409625e8434a047061c8114f65899e3d92811c6370b2d1f163f487c4a01306b428f83a92011408601880648ec71fe43b182aaa03f0244063501d8a8e0f6c1a5501b8a0a182280cc2e104ad405e016806486b30c742aa837f06b13c760898f1c88771ad41384437886e122c21d4ff1808e3fc280ac2d70391404e35a845686870c6c1a14785805a018a051c0a30e6f1cdc3c2501189ea1822807c49709261142806c02b00c5402e0158064878b0c6c01b83c49fe33fcc7f8854d821e1532804c59f0b6d3fc67f88786878b0f141a043c387860eec24e5007888a1272802c1d50151400e074803301291ede35285108eff1fa43db84f082c3044c0b047278e4e1dfa800c07101513ed600c809a8a9b15347da4fff8b4217727fec5a10c113fee21e826301bd3fe60d082c0819b03c40664ff7821e153c0a64ff58f0e3fc40a54ff3862a152c220834c9fe31e9c3aa4fef89260f1a7f6c5150ad93fae2ac86cf1fd314143074fe78ada0d2c3f387bc9fcb07640a54fe38626148c213832c9f3329cc54b85e7153d116618e83791f31115e22b849108b13ce602d8f389fc3105c22a4fdf8ca614dc28847b586361ed2139c03301d23eea138c271056a09ca7eec02b0d991cde3f187369fb7143427f81e700a6057a1aac31d06a9098602a835884bb0984157825c9e3b016c78e4fd98056018c00880968d33044401a81368d2702ac06245e38d3213dc34945df8bc613d42ef47598faa1d627ebc5430ad93f5629d813e9fa710ac24e4fd180e2024a7e7c6530d213f3632985370d213f2e17e826a8243043401281af02413f2605580ca9f8f030412d4fc58b421782366c071012d1b2636484ff0d993f0e08981638ac2058a1d9c2f707653f06054819b00e207427dfc31b096a12dc1a24fbd89ba11427ddc0710129106620c865c9f731e0c3ecc7e90fb13ede08a819b00453ed6132814c9f6700542884fb18a9e0d2e18a834a9f5f0c54023834c9f5b1d243eec7cd0fb93eae11d82c09f53044c2ae85109f4f1f043afc7e30ebd3e962b58fa382963e8630687bc8f3b1e9c3ce4f9f8fce1e5a7cec19903e53e6e1f889c08fa31bd43e84f9980620d0a7cbc5110dfa196424e4f958aa216527c9c10d1e2a0492195c31306553e463a187e78fce1e027c7c10d02413e3602580649f1715442c946558dfa19527c4c3130a320dbc1954f878c12066416046558caa12727c2c51906e215b27c1c68b0e193e0605580c6813b137c183872081330264004809c9eff12f419883c89efb1bec26d86c10e3d3dee2c584050c993d4e1758f528ceb1a1c33a85109ef30b442da87049eef138c18587af0f621dc2387c6fb05f6135c38f855905b612e438785a101913dd626b8f708767066410d81f8875f0ebc24183b29ee71be425f867d0e213dc637d82fb0e41039607080e49edf130c3874f6d87e2033e2f38eb481931be4386870f0ca614c4288406d8192002c067406b80da001c0354f6b80760cfa7b4c5a5073d0d7602c835c9ecf1bec352871f092219727b2c4e30e2e3d8e76a87a886bb0c74227855f06b93d8618287229ebf14b419e4f418c3615042b7442d8a360482214c429085a1272002c00500023d027aec24305813d6e25e83cc9eb31a143764f57847609b27aac03b01953d4e164830a9ea31f9c3de4f4f8156037a391c6fb0e453d3620b849c9e970ddc39447df8a660f041a247278e4e1f7a7a4ccc309393d1e3a287be9e8b14ec01e83409e871e9c3bf47458fd21d123a6c37b0e53155479f41e58e521d320f0c1e503c20b027a0c5190ada3c3c1964357863a0d5a79fc31d06b13ce618e8f389db704a401147939db61e4a79ec5a10c093cee37d81630aba15843914f398ac60d6279bc56102c13cd608981629e67038c0854f31817e02e40114f2f897a10ca796c31d06b93cae78c84e29e53044c2b181629e4f0b5c18847338fc61cca3c8c7f90f213c96329868e9e4712dc1e44f2189720b8478fc6f90e1d1de63f487789e3b158c0b04f1b8e761eaa395c72b0f253c663f687aa9e2f087c1884f158efe1e9c3a54f1385ae3bd2788c5910ddd1c7637d871c9e1f1de43f487be9e1b198c16687029e1716842ed47cf8f9e18a2784c19903e93c1e2a985928b3b13cc363459b8b3613cc2ce4f0589fe14143024f0389e613d43024f018e5a1fca77fc07d0b563bd23fbc5590d8d1f3e3fb87f90f9d3bf6061833b08753b9e77385b10fe218a43e9c72b0fa53b9e1678ee69df73b543f54ef98dee134c2f387129de30b2c7784ef7822a045c1604ef58332073a768c6f70bce3b42779c6f905ca175c3884edd8dea3b72778c6f50966198c3814eef8eda1cee3f7873a9ddb049c775c2dd03913ba618f832109393b9e25985b10e093b9611d8ee383320b741604ee181c212cc0724edf8fda1db276ec4b30e051ed629b83428ee71d0c306c7e70e9d182e30584fd0c191cbe39787728e4b1c943da84f09db71f543fe475d8faa1d723adc7f90eb53b6620b84349daf04b40c747d18c521c143e887ed8fde1fb276ac7f90fed3b4e16e81ca9da30bb426987171d9f0c2c39fc7f70ff21daa396c72d0e7d3b364f3808114c93b2e1f884cd09c53b2607084a7058e0392637c399078d318e63183e918dd) (q (ReplayFast.packedGroup 6 0x39a884d10501cd441e78185510b2d44163c5873ca207157c82347698ed21fca880c539027143fe3f8878b076143f601c8136a1f7053c0f950f98a5e04e287bc139026e13cc003815ea1eb01641ab50f38a5e43c6017813aa17305cc85c4efd86fe3bf2877c029219a3c547f150ed8a9e052a875c0ad048d42560299094a1d30c1c38f50e789ae1c7a872c05520813c360298f0ca1c715143718f84a03713fc80d50d98a764362870c657048d033601980cca1bf00e429c825502793da629d803d068901d603a8f68a1bb169c0d250db8a0a13d434a50d9807a0d0a86bc3b509391f362968381006e1f3286ac5252171430629690c09fcb15247f24fd181d23f42869c03301253d2e02d8f4aa19b092c86650d180b21ca2867c5270655430e2aa90c2a19b149409150cb8c820e042cb50c9873216a2863c23b04dd43163208234a1870dec13050c186ee0d0285fc56302bd42f681d8064a1770cac787856aa17300940d48f8ea16f14e409e4f4780520d940918f471fad42d611d82fd04dd3e9e10a8fa70add42ce2448454a16314bc09d4fa182de41a47d08f84a15f1d143df856aa15b0b8c0e550ab805e0192854c16102be04f4772813aa14f14ec09e50a5856e073a851c53b027542860de813a86b3013c1ac509f805e04da84ec04f0e51426e0178062a133069c11a500186fa01921e8c1eb20010f2e1e5848d07a11d5e2a7804703b20f543ab50058a9e011c30690050295425e2e78646a12b07c42ae8f349e1b07c47864f8b9f163de2849c2ff04dd424633785108f4b19447f186a30f4a1df2847c47314f13f7e17a83108f2f009c1d283fd0f321e5c3bc87e71fbd028e022901d03b6028a846c56102bd085e1408216a11711a4544508983421442843c2d504b13f9e2a185191fcd01ce2d38073034942160b68ff09c6f156471b50838d0a10c2840c431019541fe0278062a0fb14ac2a986e50b2941ee26c84e8a0f30c041604f059e0a1b3a83bc4b90e1141d628a861f0ad141ce2ad8f2ca0e31e7c39c506f896e0f1a836c0bb016941ae28b86df0ad93de60138f78a0d3075c0a55067806241962968340a0c708ec12c5061830e01aa82fc031009e019282ec23d0169416e0bf804d00cd414e3cd877a8ae30844768456f8ae213ac2b75037809e0d5a77ec04f1df9408e41b83ed1091402626f81009feb0e6c03d4fdf865613ac1a54fa5820a267a7d1c29914a93e2e7878f829f13150c1a547c38086075c2a2814a8f3b1e743e14f838a3215aa1ffcf9f07fd3de61d28f889eeb1bc432986ee8eaf1d5c7d84e3b8a2e1b7c2b84e379e0a1b123c4cf031f151d5e3c48757029538d671a8e3b02da38da71ac17102f238d279dc1e91e1b15740af435b8ac60d6a77ec55506b53b9e25380e48ff31bd477347ef8a8a3e923c0c5150f011fa62a28fa28fcb151481b47e38a8e3fd23eac1131e751f3618d905284d3015c13447bb8aa2408a3dcc61720111ec618d8fde885b043421647af8dea3de23d3c6f91f051c3e3878f748e0f12f477e432f8dea1c1a08fc10d023d049608681248247043409140e781c2039a193c313064d0ca61898328828f0c4c197410f821e051a1a6c3150699052e087814a8293043c0a447198dee1c6238ac6f70e291c4e37b87128eeb1bd478647038dea1c0a382c6f50e091c5e37b87168e831dd43a047a18f621e823cac7b10f5d1e363d887948ed31ec43c647618ed21d823c3c7a70f0d1cd63d387348f171f543c547678fde1d9a3b2c7ef0ec91e7e3fc879e8f4b1f343f2479b8fc61e6a398c7e90e6113c63dd84f08f471ee427844878f4a121a3cfc79f090d1e863d184868ecf1e8424342ab8ece0aaa3b2c7650555416628285daa0af153c02383d7069541562ad8354a03b011480e4ff7809640327eac0471fed098618e82608a4304447ea44198dfa1062090c52102413ec60238fb09ed30c7c7b44f6f8df23dba7b5c31b1ed51f7e18d87de9ebf0c6c7af465d8dfa19720d2c11503491c6e37d871a8e3f1bec38f47218df61c820afc11302bd0576089815c873f0c7c1cf413f822204fa09ec111027904e608881388277044409d415b8226056a19fc31b067d0d1618d83448b531bfc2d4470d8df21c32385c6f90e151c2637c870886b70c741ad4247822e091a210c321084104de08881368e231be43884edd85a63b721a0c31b06810cf618d833c9e6f015c79b50278abe409a7bec3011ef9027637d809c9e53016c7944f4586363d12779c4c31de5414e1df8340a0a30aec15b826ca09f008c280815ea09b105c22850358c2218120e9c6530d9d05362a2810f206a05320e6c1cd0562074a825c6b50dd941263098568a08f013c79f4fa582de3e92822c04f2083156c79f50078b4217627a8c04d20811d3e2a1874f1ea23f5a1e2c53307893fee02580629dcb0bf47724269815609a23abc7690ead1e060bc90068e9f043c18a874f0f0205347fd834c84d309a406f5043805a3e32820c17d00c53e8e0b7810f1e8207647d1503f8092019281ec063207700240544fa5821e076430d8fa4a0733e842b5503782e21b642a690359f4215b279bc11304d23cda819c07701513f4e2178fd2a063043c0ee814a865b0c4c196502f821e05327fac10f203a07747fa416380ae044c1348162a05b12d42744fe5821e3f92815c5190a82) (ReplayFast.packedGroup 6 0x2f401152659dde0c2a931c3310795498616e82bb049a072292fc0c102151f560b187d500a60ee2808c4f32021425684a87d500ae040280fc5d90066407a29ec5d50a794976199922ea4b70aec1589088a4b30aec1588258a4af02940115255847e1972929c25904b6494601c813aa49f0ba4185524d847a008a301c6010c060c1437d82dd1dc63bdc11f8510a49712f4198921b0861492626280f2a44b1afc9125247a45e001c0188f2d0721490e0fa924303f149160cf81fca1133bdc84482c0a487014c0b052418c66027291fc58b0c9548f611f82c0a4770c6c18e8388a47313dc27986caa46f0b0477b9235833a1442919cfb3015148c600c80dea45f0e4c1c4804f1e5948b602483b8a457137c38d5229818203ca913c6030a21489635c8510a44706748644f6189be3d82910c2e30122073a90fc6af21d1487617f82c0a14300d485051f185ba049c11391f104bd486e24b83c6a4330b74060809101e5458e2d791628a7b0ccc29e52178a2248440ac826ca42b0aec0e85213839a07440cc8232a4231aa43598510a12708ec849520f85ba0874099920d8332072a905c5f90bfa14427d0c5451f413d9637b8f64a32f0b3c8cb4f478a4e3d1a7c5c36f1f153f9e1b28fe69f8f1a147e3514585e645128fbc4c123ed41262a09048a323130c8c8520985960392871c17121c544ae16e912aa19714b48655069808641a2903c2cf221547ce17091f2a3db0b4c8f651cf809e473a867c029219d43b602390eca29312ac8a447c382de1f0a8f4c25123d1428e01e90a2a2e70b6c8b95185898e4612879c18521e5419e1c2906686b7016c1ad4521807a1482902c4a307ee138a885c4b1221544ee26783f12275480e05f80f29f8f08ec7e3520185a612cc8ffc73b01c947f625582d301c93f2e0a78fcaa3f7135c180871ea3f312dc20384e8a3ef03043428434a3eb17fc04e4f639ec61c5287dc2fd21f543a626f90e8a3e719fc38551f185760abc09381caa22f0b7488b8258a3df0b740939117225544461649110a3db12cc07351eb80a63f0a8a0c03b1fa64502804c5d71edd3ed618285ff0e391ede35587b687830c1c26f809d0e3e17ec3db43b9860e4022078c3b907821272066c03301e23ed406651e9815a43828e7c37d239d412628a9048a3cf0e1484e4f4f80963d3a81cc0071e7d052e81c814a8fdf14641b887eea3c7149c01491e28fc7011c3f14f8f8052149c7c751e58b9e02527d9c0171f65478e1958f151f1d46e61c091b8a3c30dd48dc4f2b9e561c120e3c035038d477e1ea8c6ca3bb00f48e951d98c6647628edc6c104e947662ae81e91ff9071e29a81c70275475e31e85290bb947562ac8608a3a706fc8b351d1805a031a8e7c02b00cd47360158094a39715a47878f78a39312cc1698704a17f016c85f51c789661c128dbc7590edd3b3676689ac91731ab4228479987b622e23cbc53300620e0c8db4003874a000a398c37921c9020e524899f01022762001c361004e0ff43cb879900061cc404151c58cde19728e1c66f0e1947068e091c313ae081452051c38406082c4f251c193fe274410889f0a33700e48cd51bf8a0a1782051c0470fdd01be03783db01451a4e01d8692a37b16847d451bb86360c741c751b98a6646de1de8340a36b19f438651b389fa17828d8c635081d46be03780828f931f247a1832a8f4f155c0af45c7897e0b843d345bb8b76171c28851ad86420c74229519787d2128c04080e7220a465a8d5c5330a6210c28d4c4dd0d6a036c22a51a785ce131c8c28f1f0cde46528d2c6ff0b4a12728d1c0d301b2008a8d0c4050b96130c20b8331231a10c46378674a33f133c37b80e1094e1d9a8cec4170865466e12a9182a3330c6c18f83c6a32f128c1d851958b8a16e428846778cee1a24288519389fe13cc34a51918b960f3a34fc2f10d3d463e78d84e2a31b15d41a78388853f023407941b7892e124c22a41b3836e0a7c0d9518b88260f2a8c4c36f1b2d461e260867d2309168e2d1839ea30b0b9c3865157898e455a8c1c539027d460618281fb8d5a136c38f41f783f60adc0fb517f8b960f1a8bec14f04e145ee2ff9176a2f3053c82881f4884b10943cf5177860a1c828bac73f0e2945ce25c8f1ea2e315840ae4775894a1dd28b7c41f016945b616d8f1ea2d7014c0ad516989360b028b3c5350275459636786eea2c712bc38251618cb210828afc65b21d5457633f8258827314d409c515b8d5e1c7a34fc4cf0d3d45660cb82050369455e1738f1e8f5f12bc3d751558b1a064a1d8c3970761454e33f870c9fff14c47ff47cf85da179c26987cea2a3055c7e5514f8b9216f4288514d85da1c52896c4d32259452e3fa910ea2930b343338702a26b0b9489a5147868e11428a2c5e90e2d450e11d825aa27319f489c51418a660d0a89fc15104d544f676f8704a277179c3e7513985ca12e438647698ed20eaa89bc397075544d625c9124a26714dc1a051318aba0572897ced50e2d44b62f38716a257049c12c5129882e114a893c39707c144962e68f1e8f9f1f3c38b4f058ab23c12891c75d03bd44862ac86c4a23f157c1aa47938f260f7288ec5f50e2d446e3fd87ed0ee9446638b879307c1445e15d81caa22b105c2185113856e072a888c4ab0cc21c0a887c6611db944363d087fe8d3f1a7c38a510b8102))) (q (q (ReplayFast.packedGroup 6 0x4c8a133c307243e07ec06f40b184ce02c209ed0b7027a14d438553d580563eea938c00924e13e562978f94a7a7174c33d870aa63f1bec77b931e816302c49e8c65b048d4f3e25f8f1ea79b12fc218524985c64922901c4c105c6022c901533385e24cca9a4c4dd1fc11a6688081390d32148487e9348a797440409c870aa7930b6c15453c783ba39529e2c03903914f0e1208fcaa783036c21d53bf85921c129ddc6a727754ef6353841d08a14eee35885ba9f2f157c7cb53b9805e3e329dbc5cf24414ed627f8fe8a7673c0c803500985ca40228e1c2e523854ec617282c0825704ac0e653af8256062a9d6c5350bb14eae03c839ea51b0c1c37d8ef7251a3c7a9d4c019002602a29d3c21b1e4d4a362e0928ca74b12f424e83bb08714e8e2d581cca7430b5c11292f8a73f00cc062539d848609b29cdc219029e0bf478441d38dde074c3785317a62e0622122c6fd048a0b029ccc5030a1218129cbc019001602529cac01901294cce2689332865f197c19753938e764d7a9c8d35f1e0245229c7d2010ff546d6088811303150aa625f91b482830aa411b8140a71b04a404781cca71702a40805389844a3c9e17c8f26a70f172c384538585b63f7a9c1d3770f6d464618d831f269646429c0c0f108614dde2619376a6ff163c326537d83164db40c8537b8ca61b1a9bcc2db256d3c5e17b8f16a6ef17449bac67b0e114a6e180929aa123130c7b7870d0b7e174484853738aaa144297ec67d0e1149c600380a8a2b30bfc97e510ba2b249c4885537184560c429b7c2db256107be87d82bb1f9501de0f78076a6db00bc8c1414184da05040ef4ef19de24d82828c14f20a245f407a90faa6d7197c374536983323bd40e5803526cf14bc09e53658a5e0732931c40524c54d8e8a884971efd3bc63a087f51de14d862599208a6bf0b2c9754eff85a612cc39d87ed1dfd4d7601680c49dff47b477f8704a6b70bc489650a7807a429a95bc223256d4d663f9872d24114d5e005801300c54d563408510a59f12cc16992cf23d94d4e00d800d012919b6190831b086119a601a803304ad13b633684ed0cd14d46176912ca44f1804913534f800e031a99bcf81266d4d3612d803904b14d2e00e800f01253cbe170868b097e1c42061c33b01863cba9a4c4bd079e125c21c5347a66e00bc12b50cf86be433a922c5010ab2491401153458b62352a9a1c19f010e3fd29a0c52f0a56097299fc50509fa1b2a99ec41722a30cc479740d781ae4542298c5310bb504d605e813504b94bb62b992eca677045408981f4a673136c391533784ae4c5409d53358a6a176a999c6a10e314cc611d86830ce6485a7fcc6ff1ff14cbe20b84bd066210c2996c4fd0bb54cae06b80d100454ca617b932785aa0c4291ec6fd24794c96019803504b9437617091529e9b12f47a6407780ee4372991cef72643131c8ab928d0b42027298fc4c31ede16fc946531da45a019293bc4c505be49da98dc6530b3a1a3a945c2df017a4a2a39fc73f26330b1418553178b220192954c2ff25514c3e34284c1261d456e180915aa62b095c29c825aa6270bfc136513f85fe44fa90ec23b24394c4612c82c1023206540d8530f81823b62986c2590a6a494a0c9c18b0326013479a41b5a4e206d2985c5351e154c2606d92d0a60f0bb418553058092018a981c4dd02013b7e2c586f092f33b7c185488d911a0a6c4bc53018d364a9e11d92a6a5ff12f41e352fd89ba036c08052fb8e5a1ffa97cc2fb06214bde2c6864c9ca305dc72852cf8e824b3a97ac499091e10ca979c73d0eb206ca978c4df1dd14b2e2a892caa5df17348ab52ed8ac21ba2975c4ad01c94ba68ab810aa233134c88c52e7895a0b1c072528d8df243a404e84df0ab24a32972d11306214b8e16e813125554b8628085070c094b7e3c2802d0026031a96ec55d0c0d4b6e16e86890ba61c2a96cc01102b53b861698ee0a4ab1074353867324a94b5e2b086eea5ab0e1c03552d386ca362a968c23b04d548b6025922ca3e303a48f8528185a612cc94052cf8fea0cba8f2d1e503914b36646817919294b2e2a98722a433130490c52c99a8a05dc67852c78ac2014c0af4f958b2a3e542a9871ca58b154c363514b85a63b843a0914aa58735d40b88d96a583093416052bf8262097281ec04920794af611d92bb8d5e09b295cc04b01bd4ade17b8310a56b012c0248100a56701340b052b185f20c42957c193031601347e152ad805a097289fc0d7227d483e2e4920ea557022c0e452a98d6a4a9e06d826ea453130491452a5895e0e9c38252a3800e056a950d1711e52056c02b8456a52b08ec93e8ee50dfa4a5294fc62f03151f5626f83070fa94a761648702a5371b0439152998cfe461294bc5cd23e54a5611d8ee505fa1bfc90b52938ab21b3a90ac2dd242a095a948c127044e0732947c5cf03990f0604e85f707814a3677480c8a51704b412b50958ba21c423eac7d5212a48aa944c5cb1edd4476269911ca50f164437852858916125c1e75283822e4932940c7051e0247b293fc6ff033a0b0293ec2dd02661a0c12c52498122492293dc58d044e049c0c55279847a3b8a939c4b305a649cc0725257814e495a93bc0bd053d49d67fb8100a4e73c0476e52718eb21cf2937c4050b9e190a936c405212d49ae09981d0a4d3015c0af5267816e) (ReplayFast.packedGroup 6 0x4b962c2806a9ccf0b54a1283109493161c294858514924b9257fc02902d2513c733874b084e3d0c0a34a4994921b9428985850a5e14a4296858715fe18aaa27c12502d2092c733544da35605a472c5429899e50a27c9c4bd08612bfe0358aff15f23e4aa0cc029084e092ca264f938b62276257fc06b0b622cc457f83a11f252bfe10d806b289d29262c3852d0b0a506457f85af14913e4e6c48d6f1b3a00a42138327051e3e4aa27cd891ade0d8c0b48d8f217e35d2a26cf93028d507e722824b1d6d50662c385290b0a4b929a7ce4902d2398a972c06b1b31462e1ad90ef8d6a3c72315c1070c552d36009934e96630b5c9724aff80d62be66c48363154b363c8138d688c57159c37285850a5e15fc294852d0b0e5064598941f138e11cc87785b1138e2be416b92e5094a07fc10d918b00fa0244a2084bd0862124424b841725fe0f94315846509962a8c27182d31e36039a315caa515fe0b4c073873d0fa618ac2f285e91ee22d3257ccaf515ee119425e911515f1507e2bf858713913c5678a81469663507c5988b2708f62d3a598cb310b5e43be7608e491d3a43bc1b18ea9204e38b2598cb2108f62cc2a25c4271d39507ea0f8b27164216bc74e8e4921de3b02a0fc9bf08ea507ca1585af07ea103c74a541f86da507c2d7942b968211ac25a8431082e2d22a0fc06b081e364aa0cc6e50a5240a42c389cca7073eb427651ab9c860d8c720502985b61c2a7b3c4b51db11eb68d585d90dfe40a23b7c21126311c7626782c909c61ea43d58ed50fda4534316c7030d364daa314c2c9042216c489e9318890319fca15446787e2179c76586290fa61eb221cc481094e5064a0f84a1134a10e4233899d0e3a26c4176944d135a19f47798995058a31bc4d582111ece16ac185876b0ede3b543e9914d0c5a1a6c2b386ec9ecf129ca0f84a1134a119c4ce8f2f05162662637c5cb25f91c7625384a1134a507c401880728321c74a2689ac8e3b4bf487485bf2705119e25384a1134a119c20b941f279226b4a0c87cf093e1c742708413066210c4345944a88cf129ca0f84a1134a4f244d68467134d1f3e16d92888e3b10e425384a1134a507ca0c89a318de51344d6867d1de626544d593c9133a0844401880705524bf49bb8e83055e0ab42d585bf04621f3c4d887b71ece489c38e544d894e507c25089a50b8e512e1498998a7ff0c249f851a18aaa0d52637c4a7283e12844d294190b964bf44d684a7094226944018807283e506423c8467133e46844d34439894e12844d28803100e507ca0c849f07ca512c4d183f107da26ac4cf85cb06624ffc1e58c6f092e0e6c33a84391de6434aa25c4a7283e5064a2585cb13560fc44d1544ba8960f9425384a1134a507ca0c89a307e20fb44d5899f066215d49ff838d07960e6c01590090125512e25389a307ca129c25089a51006201ca0f9419093e0fc41f689ab133e172c8d08331079631bca25855b0cea3cb47799438a897172c1e5928905ca50e479685550c8551262df90c88d0f17443438710a88f014c3d3532185ce4c82a0ec2c728394f4e17293d2a23b0bcc88e4fc785be3f1aa22c2cb1dcd1d3e023874e8f4b1b4c3d24f2b894a3caaa21c6b508a12eb617682eb05d22eb2a20c47b08e62c8aa1fc2d10e055076167941ca09f044c827543d8a6e0d12a1dcf010f5d50e60088007012550de2b18510a86b10d4219868d006e0d02a19c9bb0532272aa18c47b08d2293a9f2c47b27c950be79b8450a85b068c2d4542b85c21c429efd3df0ffd50a67b184e2a84f133c8a65425856a0ab412c5423899e0bb47bb40af815e031aa08c111282150861768f64a11b014c846541f894a129c4d7541d85a62e0a914c2df2451506e23d941aa0db106c836541b88fa2952a0cc4a709462682a0bc83507e620baa0ac3210a16140436384509ae735cc6b85413858e039aa08c1150395503e25284a112c950361649306a81714d42f0540988e628ea846d16b211a431aa03c4a309422972a02c5190145500e2968342986711cc2348c32a8030bb44bc4ad9894e128c2508ad89ae705e40b68d72a7ff130c1e351bf89ee46fa941c2df2506096c12c811124cd4ff626283c6a7ef04449fb506d847a41b2878c53521e146ce27991b295b7129425384a315b54fee25284a314cd422e23e908aa46f0b7491b53f9894a129c2508aeaa7ef044c0c453f58e76481a9f9c2b5055a097a83cc6fb047641e205ac0f5016935c66b881711af94fc6270810aa7df014402992d0a7db27d410189da95e70b1416488ac936726cc57953e7894a128c612524d85be3bdc92682c0a7bf1e542714af393e24f7c9f38af292f30b244bc929ca7d705bc87653e988fa11cc61a53e7840226ea62fc4a50946128462f49b9852a0a044dc4c7588fa11cc63a49b39366274410689b4a7cb11cc52653e3858a0b244f453e1850e287a918c011246126ce101820713654f7e10089d6a6ab19c49aa4eefa40e3bbc98c53dd8a1613e434a531f860e4c7a97ec4bf25f94bce04085b325e6481a885c0810b66442a0efc20103bd02c605881009fff46147ff915683bf065c0ef53db8236083c71e53a38b6602040d951c785a61cec3f691ed238e01f49d14be382362f8a9ecc5291e154f5e29c8690816302c416052ab82524aaa991c4c1086542de18386fb05ce)) (q (ReplayFast.packedGroup 6 0x2e7a134c35f204e479c6b441a982420d7c69e83671a5e409c67741218f9a0d7c217803102423e346db4121824a0d7c217803120ce0e843cb81e5030a061c134816509da395471c8e63004a06a409087470e6646bc81f8dee89db10bc83383a103ca06140c3803102ca0d7c3a98f8d00ca01246f68e1b09d700940d491af09da1cd4275874b21711d4e7c68e2289db41a48d787330ea510be092835f1aca00ec1a18341085610bc1da8c9f093a03e46b4444d84c63f52134c35f02fe359401d8343068210ac21783b5193e12746b4844d04d107960f284ed007600c46b247c79b2a0d9c6c7477da8a635d2276c1e5000e154c1af84ed1e7e193e3be8ea506da3a42276c1e5024a154c1af85970dca18ec320845f005a00ac017843704ba0734276918b23561f1c0b987c889db079422f802b024a154c1af85970c8218ec01781cd0dca00b412e8437000e193c8d584ed0f8e1f263e4824b1c311f265848af10356512a3e3ce7906c639c2327c5531e7d117e1af8af883cb0d7c09286d10aa61b9422f8aa506be165c30887b906360d0c1a0842307420d9c6ce8d950f9a46e486586351abe36646c28d9b035a14742cf85b70f8e1f2c3ee81e5217235bc08893670276092416e866b039e193c91a47b986c636223bec34706ce08d2393d1e71cf118ae0b48e5488bf0d7c0354325837a428a13cc54f1f5d09de1d480270f921ee211ace9906c63a92092c58725ca03360668b150a5a14a429785130dca1b4409282351b3a35bc014842704964e0c86642358a5a3622092cd990b6216bc6b78d9d1b12109c7c7811d80523c52066c0cd0b0e14b429785850aa604746c4836318a235bc35a81691aea363c02d8160823b161c296852f023a39040b48e571e6e389208ec11d162a04942d885af019a161c296852f0b0a144c372855306c608d435a92b3289a2bfc8138e1a846b0d8c2898efd149250647554125819a161c29685290a5e154c74e934f06c601340b08ea90d6a3bf208ec11d04ee0334315828508d630f435a8c08823b1b942c2852f0a5a033413b811d181a08d4192828904fe05a4092802d20b6303a092c0cd26822f6c35a845f17f90476372852f0a5a047428986d1024a1b942c280cd04ee08d4296852f235609e4016905b09db05a460742798a5a4d0421b828917f508d62c2909c824b36246b78d9d00520a242768fad0249047658a82130c56161c2bf852f034e09e45518235019a2c542c3852d0a52161428986e50da20474737836302d235fc73a8e5321de3bf208ec11d023616cc0d78ac70efa1c9c1b68e708e4f3a043938e6a958f35dc6c18727828e1c9c276477d8efa37340b4802b20b6393a3bec363028e1df43ee84ed1cee473c6e74aa3842608d471e440b809e1d32192ce41084e393213ccb15042618ac2c3852d0afe1b9484c8e8b084e39c213bc0cd162a18ac2c3852d0a5215fc29785850dca455c8f992fd27a64ddc38484b904ee084c13c840b08de0a245fb83f5064a16cc74a90c51cdd102e109828917ea0fd42d98eb3218a3a1a13cc27905122daa13cc28908de2db213bc27716fa11bc5bf4277841e09dc5f08c1f159a046c979427784ee16cc5ef8c2102360fe42058e4484ef09dc192846f184109de71f846f17c5033658a862b0b0e14a429785850dca09dc13c8c1b1632455c8f992fd27a61c2c9bb8ac717ba2ddc60a811b010216cc70080cd1b7909e613b8b150b0e14b429485850dca2a8c59592fd27a64ddc5918af504f22c82551c6e50b0a14a42968587162a09dc1448aa323e60a545954aa397de4bf49e9937717d62d9c5f382798b66512a13bcb150c56161c294857f0a5e16143728b2704f22a8c13b8b0504fe2f5213bcaa30dca1614297857f0a52161c3158b15164e09e4144827716212a8e58a86e50b0a14bc2bf85290b0e18ac59382790d361ad43578afb15460a245964aa38d361b942c2852f0a52161c58a857f0c562c9c13c86b50d5e2bec551828916492a8e37285850a5e15fc29485870c562c5459382790d362a8a57dcbf1160a2fb41098b1a95472c6c55181ff041608441098afb15ea0b8c9b44aa389a22c6c8a68213271e2a8a13ccbdd04f21abc60e8c171e06179c725824b1d8909e658c8bdd04f2300a593cb271802300c1428b1898032c6411d927d16ee16c49a78f371c592c9e5938281052a1a6c58886b50d5e2c9458d8b2c969f49947644b2783fe0844109911715e92c6e17684d122ea503258ac62b0b0e15fc2c28b15164e0a5460c4b158dca15fc29685870c562c5414a8c00962b2c6c5a78b490d6a0a0458a4b4f88be1194a158b4e98032c6c1428c050d6a11ac61d4b8b899e4f7c8a64a498a5a14bc8d58efd1add0d6e15682af204e0d6c135462b8a5215fc29786e5205218ac5248b8b051e0a1460090871825399e25a843097171b942c2852f0a5218ac5248b8b205211ac1428a8b0d6a28c2607ce5906c6395a5c5d029181e2cc47338b8b27b62fba607c30f20520a3c1428bef20c6303a524c6e50b0a14b42c38a4900d630366c484271b392926524862b0a5a15fc2c286e5289e303453e4c5198a2514e0b48d6e98a335d46c4835b06c6363a606cc0d15f231442348107151d303635a8417086212d4547847b050a3032843c23b210d514624b848d0861124624884e8a897512c760544f8b0e) (ReplayFast.packedGroup 6 0x51429f85450e8e1d4a0a2c16502f606042b780050c1a1bf437d81450ada1f0c81782630e661d242af874b889e1b3a3a4c7e702ca18347f2902f04c61f0c24d86fd092a123c37d84990e921b3c2ac80f51e911d2621e834d01ea32fa399c1650ade18342a6873181ea331a2b6c14502ca05ec0c0856f000a1f9c15c82bd0ada33dc1a6843d0e621ccc136874a8e671bfc15f82b90df615643a4860e8e631ccc398474b82f63d3c666456d82f605940c0856f000a117c3df8779005e0ae415e856d04da1d1c666804b1e9e0d3c032474782f60c7401786ff0dfa123c24c81110e6a144429c812f199a02ac840456d863a1bfc24d8495091e04442af90271f2e1cd41be85350a7233d467c8cfd0c4234020a2c16502f606042b7800508be1efc3bc860d0dfe126c24a848f022200040a2856d063a157c7cb87350a721d1c67a8fe31a011d1e3e180f5197a3f8c662456d82ca05ec0c0856f000a18343a380f50ad91d1e0bd8cf7008a1cc607a8cb8828b05940bd81810ade0014306814501ea15b467b8045197115b63e18047197d085e67c80471a49051607a856d02ca05ec0c0856f000a117c3e0875f0c1a00bc15f82b903e6051410b87c304ca331a10bc21719f20df47c6421782ca189410b4145828a1cc22b6c2bd057205ec1368165030215bc002860d0dfe0afc37d80f503e627bc39887c303b215b466147318dfe1bec65c81db19fe15b62ad860e800b183415c82bd19e6151466e856d0f7e1de43a3826d1a2a09942a68fd50292010c6848cbb1a2a1b6437d80051a0e0de43988c111a2217d46054005800200bc0028fe3199e108c68982551f911d1e306856d0f7e1de466e87e70dfe126c24a848f02221d1c684831d0abe409c7cb873506fa14d429c8d071a16343c3108d128e8f337437d90ed1faa09e40ea8263087a3fac68887e301ea32ea2b6c1110ad915be0c0817b030a059408887bd0e8e3434679856d8ada34542a2906b1a261bfc87186e31a0e15bc7f687b11a1e15643cb8d110c32342a2b6c5450db215bc2b68fed0a32343c68387350f2e342c7f886191a12156c688474981ea07ca3a3c18502ca05ec3de845f1a891cd637f86fd02220c6c29d85108c43147421383a3064d117e01786ff0dfa044422f831d0c4214ec288853f0ab61e04371856f1e8218946a391e11a69188618e86ff09361bf424a848f022218847cb85110a7e156c39a8d1f1a421b647a047358a3240ac2b686d91a9d188629a85390e6a151467e8d010c4238ea39ac78120d6352222fc6ff0df61cd43a387530e96075422f8cf50e923e0c2ac903488bf34bc9f587550f0e09e421e8d23008e1bec28c8f8308be1f9430886d11c6e35523a5c74b0ea7150c2a28cf68e971bfc37d874b0ab2181c3088f831a451d2e6aa86fb0db215bc308860a8e9333dc67a8d030db2117a3a3c6ff0dfa044418d853b0a2214fc2ac87471a061e0436c8cfd0ade1e5c3128cf88e8f1e04371856f0c4a1d1c7f88d290f2e34923a3cec30f2e34e239acd510dc63d02399c7e70c1a1f0c67f901d19ed1c9e86c84031ed1047e2038635013237a42038099023e357a1d6c16f008e052a08fc40701321c9c31884090c2241141d6811f0092408439987471bba371c6eb854302de146439a474781321ccc28a8ddf1b96150c0b787358ad61ef40b78049200a002403247338092408439a411f875a1024822840701321c9c3188733023d1cd61b583711ba51cce8228734823f101c04c840907ca18443a381750a361d242a287330ad636a43df81ab0e8a047a3a4c51b02ea371c6e181ab0a8642bc08f4747880e102430887471b8e36a46de87331e8a14646eb47478c2214543a38dc31b4e1cce02187328e8f10243a38da3005e3e346d047478a2a18440228dcb0e6705bc0eb814a875b1024822840701321c9c31886110e661cd46ef8dc10a8602641f281750a3615ac3df8745023e06ac6f5411f970e2aa45c4811f1f1e0e5c25882cb22120eb239ac36b1bbd1cce026802f02f6019a393c6391ba1149629b8f6689df0fdc2d78f2a89db13b454c85b514c513b62d985b114cd117e28c83651fad10be12690ea829715140a5442b8bd23d92205c2d10b623caa134c2e10972454a0f2c76d03531cec773414782f6403207fc2dd1dc649fc30440f186be079407880ff028e05fc60790271c3d051e078845e82431ee46c740ff81e203fc1af8af91c4a410c70540ff8dca07942c680f102ca0d7c1b180ff204e193c6c78eab030a148c21391ab005243343a58f43028e0e8420740ff83ca03c41af80ff0242061457c40ff8dca03c407f83631d563adc2058d9c82430d8c71386d103ca03c407f84270a4605940908029049643343a187491c5235a430687dd2186061c3358ded1c4613bc834412186be154c8238d6e81ff0d7c1f2864f204e0db471240f183ca048407880ff06ce06a43e3817f1cb106a68f38f4b1ae903fe72f817f1e961f1a078c12106be09a43e3803101e23e3471440f1824209a43e39067024a07940c38185035216340b286e50da20d9c39383671d56383c1af8e430496149421587c700620d0c21180ff01e110ae08f90b90356377c1e28ea881ff1d0c3a4860d0fba19ac27790691c4e03fc6f940f186be1f1c01883430856390c25e8fd309d203c41dd8ea9039a188c0d58b9507da)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c00286ff0dfa1bec0888003037a14bc2a88fb30a22003c85883290c0a0afc1598637039e403464f43298dfe1be431785d8837b348c00281bd07460e941948d3f038e32aa194cd23037a0e940028af10652348c0de83a3111605e468743298006348c0de83a311161f0c1e386ff0df62c242a38d3f064f05c467e41bd8006348c3e183c7068e1ee400281bd00820ca469f832b064e34343118c47160a0e32195c0411a7e1bec19581eb0c150cae5248cfb0a3e1ee400286fb19823c0c82b90a10f0632ac3bc856c865306f43e183c7068e1ee40028523188e0e3401793050f8606f41e3852300060ca400286fb1e06315485083d706563282291c1bd0f860f1c020861f1a950ca60de80030a460c9e37f82bf05721bec302860b0aba07ca0dec0031a461f0c1e387b9000a0ca40de81c7161232ac1938ca10a4700147868523160a322a291c88b000a05bc5828c8c837b0ca40018d2311161f0c1e387b9000a1bfc37d864d0a8e351419381bd0d9a05c465241bd800a32840de8c84864f14641a383d715fe31143c1838d0ef20c9c2118cd9196a03a496f43298c221f0c194864d1a8a0cae37d86ff0006151c69187b91ef20cac3bb87e70a45151e0f4855d0c1d148e36887b90dfa1bec6828279087a448422f432b8a8614648e543298f860f1c5848535000600141948d051a2e05b444543298dfa3c348de892d07ae3322001c0031aa1051e0248aa280071f0c69183c707aa0ca40018b21008234fc30c8c550f860f1c691834706520f5400187b91642010469f861918920e3400283a5195a06f457a804d028d010637f86f92759000e3e183c71a460ca41ea888b000a1bfc37e86f90222184429181c70a6a178458481a7000601048a7832b1259010669183d5000a071c3e183c716121bfc37c85350bc2069c001888b0a020104195c3a50a8d010669183d5000a071c3e183c70dfe1be429a85e1034e000c28c888b068e1ee4622838d0aea0cac3bc80408007000c6554575961200140e3802715f6151e0bc8ca680830f542a387b9000a1e0c1a580412135148e3e183c71a46190c194c3d50dfe1bf4088852f0652144449683a3074a2be2194c52f07aa1ee400286ff0dfa1be42ab85750bb22c8467e8fb10f062bd43bc90a1195a009c1d28329188a0cac2bc84230a461a3c6a44af5857e0ae40fa8af496430e8c30a8c5495eb33f4687861d03b22f1a2bac5570a5e1ee400286ff057e1bf415c81110c2215d458a83a3074a2bd467e8cad2142343c0fa81d917692c5662a8c45125a15d42884b11874e0ff2584c6ff0df214d40df85e0960b012484d4aff808a0f5c7c4488b9116348a57dc0050dfe1bf437c8111038e14d465585110aea176257ccd4b15eb0014578488b800a123c24c8cd921be10c44454acd800a35240e38cb0837b06f47ec488b91162aa63e18d3c8adb009c2b6488b800a336486f8aa907460e94566888b15e3071c65a488b8a5e1ee400286ff0dfa04446a48cad2142343c44585110aae154467e87571a8d222e213888a959b0e941d18acd0f2e320c00281c7192d2b3600280390f860d1c1c68acd26ae031a566c3a5000a437c01c8063008201240748cb11956328436f83d71fcd2b1e8068cac95531f0c1e38005137d2a9666a81c719451f962c5923a8f8700143e190df190e00bc3f247c38f86337c5548c8e8fcb3fec66547c38f86109c64d8aa919d51f0e3f28499091e10c455287c3000a1b8c3788b42954b1f0c5528d448f9714e43e54aa58f862a943dc800502e21b8c6458781191e0d1c1c7848f093210c464d8427189e322479b86ec954b1f0c5528aa919c92a96552802f000a3fec0b88cda955300bc0028ffa954b0134551c02f000a018a524c6ff0df607a496e4149992e052464647e58f8635123e5c0050dfa1be486f92f50d1d1f263e485eb0bea314a3e4cc4d0bd231223e1c00525aa327a1e3c0050936123c1e481c7078d1ee63dc8c9e8f831e1c7a247b986be1e5e002806a8f0f001424d848f23ba0c941e645b78b3e184c2db4781a1be321a3afc00500d11d56088852f0e8d1d2637f86fb0ab61d2431c86048ea71bfc37e831d286d1c76252871c8e9f189430c8d108e971b747c247498dfe0afc15c86fb0ab643940f9860e8e8f1bfc37e831d26e51b3601a81bd0d99052631f81488e671bfc24d8495091e348468c831d1f2d0146028874e800b001464f456f9776179c5dc456d87520caa0a4c6ff0df205222a6c6ff0df218443098c97029306fc99a41458bce3542087c0431f4100160878149000a05141b58ce088bf1b646aa4149830a35120a2c005009e0d7c855410f800a0d7c9dc4005830a00140a2810f1a4d0516002818502ca15bc306817b19f606046868ce50fce1bec023854f21da3f5413c8fe520d207541318733087a3fac6a0410f800a06140b2856f0c1a05ec67d81811a1a339437e86fb028a33040eb804320d2043c2a6853f04c61d2c6a14145830a001407a8ce4800b15bc306818102f6059415c82bd000a117c3df8779028a09ac2b685450f861bf424a86fb093232dc024814919da1d1c6708453008e1b3c7f2855919d11d1e37f849b092a123c088831d0abe3e5c39a85350a72337c6738ceb0c42338c1be82608293125424c869b04ca3fc422a814919c207648398ce88adb05ec66d814582f6) (ReplayFast.packedGroup 6 0x19ac630896d18f60cac3eb403da3ba342a001c32500b6000439a80050006158401e832723ba0f4a01ec3250ace01040028001214e1bec0378003007a0f1c364403d80021cd400185610d66157c64f8005007a16b2037c3250dc6000439a80030d6200144e5400380820c942b380010e6a001485387b9092a12647ac800300de1b8c5a58b29082b0d3c228406f800601040028001214e0c942b38f59193e016c1f28735092a126403784150f8247741bc8d291d86351c22886d723bd105624a84990dc60f4c2b1845115110f4e0bc857480df0c9402d80010e6a1ee4002855b0aba05e419391dd0ad1000e192805b00021cd4002848f0006156c20a91dd07a5000e001848f064a016c00080051a8e47743104003887a01bc00144158ab605e420a448f864a1b8c02080050002429c2b38f5907ca1ee424a848f16520cc459a84e916760fa45a8406f993e00041bc903680070104192856700b6000400290a70f72000c1e981c723ba10540378d2d0dae338407a85e5057e0ae40fc8cbf03b63d645e4406f888233b4659806f0e610f4e69484411d8501061928567193e0f94002800121461cd429d831b0dfe1bf424a849908b243647b4878707a63ea42b0874f24da11442a28b391692010430e4545800214ec1e9832507ca3da43c386ff06361bf47d485450c4305e46884545993e1514020c3d50081187669584411a9d151619280010a760f947b4878707a61bfc18d86fd1f521d3c00290a321b2159c9368a70882b34242208d1487a70f940008f690f0e14ec64f90d908b20c942b38735000a428c15f82b90a8a1d3c0fa856524da0f4c20a857582e233ca1e9c69b0df21bec5ab8b3916020f4c2fa86b11e4a2d4c36e8d4c882b05e419243d38de61be437d8b4116ae2d5459c8b01169212ac26985f505e610546958c810e320f4c8864545892a000429d8c9f08b2126439a855908a20f947b48787064a159c02d800521461ee415c86fb057a151486f86e304da1bb42b4862502f22d4c5a58b1716b2173c3508ec28ad3342467985691a2915166688ccf19aa335c66685cf0c4a11040b78b4888bf19447f98fb90cd50c9664f8001028e0e14002805b1a7e477468687491a4e0f9439a90a70a76428c18d87b90dfe1bf424a8499064a33ec7d485611a82350c228861d07aa1b6c2208c6b18da425c7ac8f68864b05b47f887571a8615646a041478f2e327a02dcc9f000a000485185ab057e0acc02d81cf092a0ae40a39274808300043cb8379000a00f41ec804080b70f9400087350a761ee400286ff0dfa04443e083250f0e016c1c287550aa232446418c99074e18541ea8b1480b70f9424a848f09d2001400090a707ca1e1c7b4805b078f1a14378405b80020f943c38005064a15d42a28735078e016c2ac845f18c631f22bac0010a8a0f943e0803d07223d441f280010b561cd42ba85590c8516b624a82b90df60af424c8ffb04d6114c364457580020f943c38f69000a151419290a70f723d6422f8a65074e32a46558ca5196615a60b88ff088bf117c6a2454580020f943c38f69000a0c943e090a70a760c6c37f849b092a123c08887531f2e0de46458c83192a3d641d386e302e22cd2291c44116910f1e30f8d4480b732d402d83a718a9016e6a8800387aa34ba000c00300021d546974001800215d2020d305197d00062d683e5078e0014088805b0c46000464b8c8f038e14d458480410ebe320c3a98c8d0c2215043998c8a8003013c00085230ebe151465680052019151600085230ebe044437e86ff063a351c2ad85110a723524213874b0d9a14642d683e5078e1bec1d28f790ef21efc81a81110dfa1bfc18e855b0a2214e46a4804f0f7215a42a2862119f91d7e18e85ad07ca0f1c00286ff0dfa04440e38535161201043a985110c2214fc2ad8caf1a2233fc399c16f1f15148e18e86ff0dfa044468e8d1f0a6a156c28840018b5a0f941e380030f72044430c80011a3a14d458485230ea61ccc68381a719ea1b640b781d91f4d00062a085ad0c321ee400285190e9615a43df87791ef2000456690df154900063dc85410b5a186428c874b0ad21efc3bc8f79009e0f941e3800502223f8c0008ac7038e14d45848753194e1fbc652474b863a16b41f283c70dfa044436887cb0dba1b5c6a48d530082148c2af914e8d9b0014247849925ea437c218462380b60c742d683e5078e001437f82bf0dfa0ae40888d3f1a36071c29a8b0919561d4c2888d0d074a33ec2ad8d4103ea07640b68afc80b7001402d802f20fd188608887530a72001478e85631e5a1b748258c5c80b7188c2d5831d0b5a0f941e387b9000a1bfc37e8111192a3264647861f0ab60e8c288853919361b7c02d90750f7e1de4310405b992a1514645805b1e764b343268b328c4716b43dc80050c2a1d2464a8c8f0a821d2c646862319063e2c7bc877b0f361b3464281711916079c85f46cd8c2a1b32311c5ad191e1ee400290a10a72188c64d474b8b5a1d2464783a30c2a17942d583e5078e00140ff8647259a2cca3a4c04f15451b361ec8b108c47188c31045ad9a7a000c69785ad193d188e3bc86dd0f7e41222d6c02f009e0df43af4575800634ba2b6cf390e91151e7f18f0f0e95148e37f86f928150cae2d6872486530134031400380062aa20dec6ff0aa21bec30240038f86)) (q (ReplayFast.packedGroup 6 0x19323b9c12704b91d7e4388913010222723abc58d0dd11d564b2821710e91d4e31c809c8e9716d48cb456786024af2291c90d0a4611cc4b24523863a0c6c190847d130e420c8fb848910f63b2439c84691daa25d4291845113221a6ca1340cf8e6a159c0674733863e0c6c8bf457589721be42ba40cf819e1d2c399474f80c60e2a399c0cf0c3b12e483d461b89720cae26b84e8819f033c19583758242217c1928806865712ec1ba414584363c4a067c61b065604840a285070a02181430e893b12a226441f580ce8c3b0c9408288068c3704843aa432b8242051430e84f90a0e176c18d84b7063e0f240488733100e0cac42f41458a0e140430284f9028a1764201891f122e24a42f38d510c35051630d85070a0218143a78403123e245c0a289288e9f1d4c49689490e9e25423a9c5070a0218143a9875592fe0c9408288768ea705144c8893d0e9f16bc6a5474b8df2186a3a4c21710bd1cd6090882e8e67249c10b88708e631cc449985b5114d1cc62d785b1113d1c9e26a84528de70bdc7ce46d78ee64352366c31b0d9a0d8c1b58e9a8d9b0c7418d8e9106e23a9a364ce7306e239a2350c4d509d111be0d58f8e824311bc090464f8cfa0c6c19093cc82430c6c18e81208a47136c291461b863e0c8430d46238b1a08843224621863a0c84a21461d896e466210bc325081a187410b831d06c634ba30ec31d063e0c6c190864f0c37139c2dbc4e50939085e18e831b042e0f9432745638ee64332206c325063a0c6c206864e88f30c941af8017001e01a420683251b2a0c7423c83611b1d11e618d8d88878f0f1c770446f86be16b2206c40d10991196a1d9206881b11bc1f2840d0a7e0c9425984e308f2119426484cf0ac625844ab852312d11036192835f081916b600b800f00c911be192846f1099151616a92b6877b082c7a943258a8a0c941de457589b23ba21dec3bd1081159e18e8017001e0c6c204838b0712163c03143bd877a05e44264437818a10da2b1c3bf0ae9148e18e8321117105e60bc84b30a7e148c271453b8a7625da2a2c54502f2085c259856724021eac426856309c515d625e866c8acf13240bc84b30ace15a629f84e28acf05e410b884c8ac70c7419084cb099a133c4a288b912a5153678c91c88a8b21640bc821707a711f4426421787a6139c10b43d386363a62195c403065505e6417817907ca0c7418d83890a8a162c285870109f20ef434783e506560c6c4208859106a19841e98e9e82f30f9418d831d071215142c5858f02f222322a2c17907ca0c6c18e83890716140427c854d0b2a061442683e501c61c0427c8021001e142c1de80c70d1e09741958545125e4e44464454d87ca0c6c18e83890716005c007859100c50cae25b832a8a8b214c1f5883a82f305e429fd2010f5514ee8d6831d01b65052291c4cd10751456239847d12c112562398968891f0b4c39d87ed254a47b20bcc4b307ca0c6c18e838908e6117c0bc84950b1611f42474495892a24b41fb8948892b0fa41f88932891f24dc1f4894c88bf0f9418d831d071211f44b0858b12b63b2c4a0445988e6246a1e9c3a507464a021e3cf0123910ef61de83bf8cbe49ca1dec31b0642399a1bac6fb09ae3ba2195c31f063646641e485ab064f01f49404325884e49ca10bc31b1a4613947744179863e0c6c19084bd08624bfc1e4865f0b5601f496741498ab218cc7fe4147870e19042cd40a389e613f42ee405ba7ee2212020c1130a223ecc00790a8807b0b442d884a50e09001601887b4800710cc89984348003126424a86fd0dfe00143dc80010636428c29d87350006010402d803d084643647b487871a16028c6988179028e158c7d485611a4a34d49368d3908a2186c2914147828e1164649414799f205e469282171fe21fa469c85591a69028e0208003000200f42118f690f0e342c39a87b90eaa154c2ab8d251a72421467c403d8082000c0008735092a0ae415e8499007a34c43aa85530aae11441368ce319a63d3c649403d8082000c002803d21be334a01ec0410006016c00087350a7e001485382490f7234dc28b81471a6a028c835904902f200f469940a3800601043dc80010e6a0014853824900b634dc28b81471a6a0acc15e825b0ace1efc3de87d90fce19ac3288d390abe15846928cf9042e05c40a680a304f2338c1318d0b087a3d3c1c887c0828f156c2ae85591a4a085c22f8d3880b7000c02080010e6a1b6c3718d390aa634c2020c05b000a1e04020406f8d62114202dc00500020e0c03540518dc63512020c001008243641c18381192a001400090a300823da41df82bf05660ef40e781ff21b210141d0837507020e0c39381a70e6a14ec18d87b90dfe1bf424a8499193632440a486df00a205c46458fa90ac232643768451193a15342208c7880a3326c28b86df0a7e125424c906b00a21efc2ac87c50b6e3262028c6ed08a22d0c5a5845d16a10106000814706ea0e041c182b3000a429c15e825b01761cd43dc80410ab2158464a86e31936324464c8c8b0a2e05c43f18c8900a23212020c001028e0dd41c08383000a429c24a84991eb2114464a86e300824b345a58c9d08823242020c1ff000a0004853814707023d6419883750706108c37184950932114400087350a7e001485382490df2052464d8c9d1922145432883150882) (ReplayFast.packedGroup 6 0x15d4722813b02f6060404b85ad0752184c7498de104ee39ea1d4c0eb1bca39fc0d683a88c27184c42945ad81d60c7418d8ea31d623a547568e5d280a39f22bac50709f210342ee8321013615d21d4c0eb06363a5c007801d113e0ea404b8de48aeb10341908574838f103419085750642103418d831d071643cc722850709f2177404dc00f063600748ab8eb301361e0c0e38de68aeb141c27c85dd0e623aca206c31d002e003c18d8575081a0e322bac58f002e0c74007831b0e9d1036206826684ef147c13b440d8456018a190c1070fde2132133c0eb0c9508d61b2882e842f040c9a541c7835e227a0bac2bf10e903ae075884d020a05d20bccdc502d637820bac0eb109a201c10b857510bd03ae0ba80eb0bca099c2068835064220a2075c1c7081a05e413384cf02ea03ac2f281030fd23d94271829d05e21ea43d58ed50fda1c4c2d69379063a3a942a5831b1d32007400780951bce009c3f4850709f21784759823508d21e943c18703127516b616b92b6881b05d43f743e1819603ca1d6c5ad0a15099e075826710c905e6075826710ca133c37b817902ea03ac31883ad07ca1794a108f6509c623cc15382f10f521eac4718ed50f221c4c47b839707c20f743b3809f0886456447e417982f203ac31c82d525610c9616a8fde82f305d407586310c72099c0bc832506121b343108991042e1032366c32502f205d40758631075a0f9426784e30f561cec23e8937020621e44119207119222aa316c4dd01b6116a192c17902ea03ac1f282670bca11f41924621927a13e4007801d22ae232404d887d027e22cc0408dd11bd60f6e0d58dc0875b0f6c8ab87e8864b24dc4838321131905e6075863107ca05d413385e502f20c948ab92fd0fd2508424a432581d60f940ba82670bca0f6ca10828b11bd0c86251942082f305d419283db01d618d41f282670bca1b34239846902f20eb4190440d921e040c43e43ad82ea0f6c075863507ca099c2f285070a02005c00783ad121e24a48dd860f00c63c5c16c88be875b133c7b284e3053a1ea43d58ed50fda18b43894321921a040c43d41798042003c18d832101c605e406288bf1eca1d544ba843305e2122431088ec864b03ac31c863122ae0c94434886f270a09ec435432581d618c497e832508e6233a192c17501d618c48ab87e907ca099ca2287410f66138c23984c90995071e07582670a0e14043074175881a0e8407582670c22141c280831d063e0c6c3f28325098a1b7c9fe83c90c663a647528e831d5e1f5c2a1851902ea39140e38d9502f6183c72f81d507591b7e3f2840d020603ac318915704ce179442f8865094a1b7c7b247e581d622e41ba47339b1222bc6c741758a3200a40ba90ba881b03ac18f831b07ca1ccc20693fd06e91b6623887e5104510361f280eb0e6616ac2e7840d100e040c44d885f094a1b64382489b81d61034403810304ce1fac76a88650bca133c38b86df85da20a236cc2c905a2226a206c0eb07ca1ccc270840d10bd1b5636c86df0daa3af236ccec70db23aea457c3651b2d21de28384f910ee1772398c73112fe22bc2d9893a8e9340243a448758002072a3ebc31d06363a6475283651d5d193e8c48d888a77463c90343d3859e06b407340eb87a6033c42680eb0a764b8442387d710f2033c42684bd08e221d229dc21710be03ac26187d725c1132e067884d099e132c4b4864f0a75235e167910a81d7033c20880ea917f264410b887c87a7141c28083d30c0921c600082bf0566086c0e543d3819e1bec075841109be21c2075c0cf109a141c28084f9063a0c6c30492e1108e22fc1c583890b2a061c28783d30fae03ac70943d3819e213442383050216203441180cf07a522fe9708121019e2134423847d124522462d991968de7086c37948778986176a336c4c10cd9211e18381fb08d2211a42cc2c922c5143e42983f11075142e18d850b1b220d946c3450b863a0c6c74692d31d410c9618f831b0c6a18bc9fe426784ce143c43b932110ee216443b8325126e1f5c2608471125d0c961ed832510ee1f5c260883b099a0fa427187ab0f661fb4397850b1082444442f450b89f2142c34786fb130e25843d791491156235c14088e904763b9445f8f53040e44ac4484917a7ea1eaa464c2e50f8a17349e793dc917340248c848a785ca3c7a446c3e909c521de9ff8324904721e410b898688f30c1c0fd42678042005c00e84df23ea0c1c133938a87b71294251893a864b0c94414847910be0b6c43b847910be040c00e800f0f9e025441a880705b60bec37d83db05f6203616d831087b7203441d85070a0213e418e8017001e007411482230276204c054881702be069404082c1111a050c411823b103a046c7228dbb1b4618e41ed8dbe911b370c6d28dc507b618e46e44479914e138423c888c914f08ac97c82d9042e201a446c103100d222e16a887784564be2438c4c51dd10c96192887090e70bec16b8229062121c63f7880710b313143eb43258fde20a43e7883b07da0c9442f47ef906a0fa441d47e9894e128c43947d987d60e5c87f47d78df64bc23e5c5cb22ad1f1617285cd0e151f0e17291248e67130c39943b187d60ec23e0c5cd24191ee618d832126451ed617380f28f2f04ec12e4787898643723c1ce990752379a3c0c23b0ef70bd413547778b16))) (q (q (ReplayFast.packedGroup 6 0x1932332c4a512f118ae37d83071ded0f6e1ed802110490f6e43d82d98532215210bc4c70f69076e412880f0422213a0d7c83b11860a2c47041ad835a225445a8211117506b60d68899041622920d6c203040a24020d5c113022218ac71e402185f20082034c5e5042e076c0ec8dee8043008415983108043045408b802105b60b02010c1ab1dee06b401088a5115a0b6443384b305aa21a445192010f563b2c450402180420b544568069103a06ba034c58d0b1601a2010c113022200820d7c2d924e6219a0d6c1ad1ded01a6006801500d106b616c86670cca04440d683db1ba206b608881af035a38f2332c00d0036024a0d5c6671dee4fdc16a81ab10fe0a3c44b41aba7ee0b64006801b1012199404981aa8ccb04440d781ad1ad906ae08981111ab206ac0b68db88cc719844c188d90cca258a330c663119a1984469466791563bda331c6630cce2572455c2d905aa200c42d881909664d648e448a9822a045c16b82c0913f215442d8663103122762eb82e52821226e17c82db1ded221e16b800d022a044400d822923ca504243ec113002a007c08b931301bd21ee089800d002a044498b91b48ef7044c08b877a90f345440748f7e90ef3b444a7486590ca206243ac015003647d4054486f89a22c6c8a681ff238e1fea435c5910dd921a640c810710cb0a2c412485f880613a2429c40909d121361098ed0908f20d441d82f91dee007c0068841818a336241dc27b0502231241ac00d003e045c088825904ae1a1406347c1843a1f02417c2211053163c8da48238df20b9c77b481d9152225c33188ac902f16e440b87210912124c78f82b10b51205e15682b71e3e12342d4481387d6449a1fcc3f914a60fc452543f987f20fb45384807829e3d5a276c4ed13b627942d789e8870310442098381079d1fbe0fc933b0ce900860c5802110fd1fa6008800701291f962eb92208faf0bac1018eee8f930684a2447b98a563c92064c0c90e3d1ede20f80d308a9003e00c8013001d1af635e86b709f11a4e95c800b1f190a7e164913d061502fe17384c7017e0a7a218c4350d2610c23d2c4d709721c7c0648720837706ec0e282c084cb38841328e1c8f331c34244871f1dee17723b3c4fd047613fc27985ac8ebf0b948e193d31e3e170427c40c98ab23c7c2d080c88eab1abc8fd4751857a1be4159800104ae1a5a3a7c4d520991b2e36590790d89003e00792828e93003c91b4745801e493239ac00f24cd1cc600793548e1f003c99546df801e4eea36cc00f21211b3600793308cef003c9134675801e495a301c00f0c0519b600790888c43003c92d43c1801e0f02309c00f2529178600792248bbb003c3db45bb801e453a2d6c00f242d1666007920a8aeb003c908456f801e468a293c00f234d148e00791948a2b003c2dd4511801e19da287c00f1e61142e0078fb68a0f003c33a4501801e1c3a064c00f019113e600785108047003c01144cb8b261664320818889933cfc27e839e892b1d3400390c088bf136c356871a87ff0da41ff8afe88b322f414c88b4885700cc7e8440d80620cfa0a5c1dd0086052a1e2c001057e0acc0e483c502e90eee3e4856f17690ece0188f8c87530ea464f40518da201441d686db1aa90eb637e86fb25890ea666c904319dd00de0798433086a00dc29b83bb06810e3600781cf039601c476d437585f64ce2190c2bb0562095a066c59b0aa603342cb412182420a4c1458b1c82432c0c14c8b0c819f033c59f84691679033e2398463168d003e00780cf1099003e1908807001e19b4090431f8b161bb2090c4731081003e1c6800f0a2a03043dc400f8cbe0dd400788470cfe1a142918121092a503c267929d0fe61e5418f438d86ea0a2c40e4375801e20a2190c4e1001e3cca18fc47308be138a18dc6b522f9060e26b871a81d70c04390400f81d6003c18e8864801f041c426831f106a128c18d818310a6003c07584cf09c61ea476a8791228a205c1d9809f1076179c893431f801e040c3a48806863b137c7b8431b8306041c287884c84ef0bd48634267899e451211ac2f30855085e6f893c71d11071e17b821b1e11060e007817984523c9a09dc22b1fbd003e0818807020e2134253800f0f561cec40982cf01c9003e083884d0276003c1f280eb09c613242398f71099504ee08183748243048422c409b8cc250fa04bc22b22a9019e252943e804338d40b981691ca100762c586ee801f1cd40078107109a0c7c18d821707923dfc00e84c509861b643aa401d863e0c6c1e488770795005e16792ea801f041c426813b282e04ec00b800f0136008400e80671b25007604d8021003a025c0bf8d92812f026c010831b1d2a025c722852702ca03ac758831d1d46007472e804702f2061c73e81d91fca1d443a290b91bc63f746fa81f70f3105e604d80211b25025e04d8021003a43cc6c94021803a141c27c91d726de178200ec13b0a0e13e40108017001e00740c185dd04ce08ac111810323a6025c033904f1c8a142c443875f02f1060e04d813b063a0c6c7518e95046a3ab204dc13b01d616ac04d8643075a071a04dc5ab01d6026c324936f0e61026e2d5813b0a0213e413b87310b2e060c04d8e4484ef003c11580170276019c6ca41c7913a244c2d9891e8277141c27c831d001e0c6c00e835f064210342ee81c7071a) (ReplayFast.packedGroup 6 0x21942848503102a0b8c43686070226045c1198d051aa2053422c851b81ea09aa22cc84103ba11620a6c3a906be0a8c0898d0502ca098c08b86d10b2209ac07a8d451082146c021814c90db1bec1808ef68cc320c4082890912062314778886c85b319840768823020e20c4082886d1212240c16c8ef1118919860768869020a198240ac0ed04522054412486585c63bda40ac81501da2194171862a90cb03b41148823116d205643080ed0452209441181ff10b620547a9876b1daa447441b4853896a214a41ac83510d121066648ef681db03b441ec82310b503b6076883d104a200e0818802907b03b4255c0e3001a007c412830d061e220c4208ef681db03b440a429f8bca44ba076c82303fe0bac41e885b094a0a7c2d5883d061208c44118af303fe03b4255483d90462124418c105035912ae25284e1101e205441b82eb099a0a7c2558f770b6a20f481188d9106103b6579800d0036024c076862b11020c2c3b58ed5102a20dc88e8860903313ec2868691113e3b02255c2c906161db43f68117022212ac8a489791032197c43f82589047208c186882505fe0a0440f4823904621dc41248239046044c006811702220c24432889311520b8412c868b1f0221541358283103d2366931882a91a7105c7f090ef08a5233e78e942e8db30b6c36c471189861c42466c64b0b421932464c0a7014a008c38793c29187163411088c1832200bc0c548bf848245ba155c197055522f6354824304dd106625f867d25fa17142dc870d0dce0abc2b9841909f122ee37580f10de122e610e8ef481bf002c00380de8ea31bf43a841bb800206ea459c001259122a617088b28d4312d4350489b8c5e4f62443c02d1ff51ede26e87b6801f002c007488585ea3d5a0c3c4b52229051e0c381468d0f130c34345d7856e175a0bac2b302e920be2e1922290530df482242a3800233c20a0c2a302811f062b092448b5b0bf42d646cd85fa1b32310c2e52519175e15f862083e7136c35e871e83b70b6c17d80c981923dc20ebc2e71de6175c048924921be484a0e3c2fb03f505b625289cc80d306649db405b901e14242818113022a045c0ff805b02da0b5ca0881db038e17340b98607102a03ec0ff80691bf2075c73241c78206071a0edc115022e1bec17d82c0838f216c0ff811502220b5c0e4807d282216ac940880282db016c41281c7102a044c0068015022207fc103880902da01940c441c7902a082c42741738df24ec20b6c1ff040e20a4404405b83e6203c0068115003e044400d81ff00b6038c0b681731212071c3a087f523923b742d5865f039a3b4c04a88c5018a4e4447c84bd10d23b6447f846911f5071e2598115022247b4904807d1dd623120b9c113038e22a444386fb273105b637c88a903b5016e44d880f0a12140c089805b038e22a437d86050206221a02dc1f3101e142427d8115022207fc43682e32822072404885d90226003400a811103fe016c0b2816d02e6018c6b5405b801a005402d8885105e01920f9c1f3101d076e08881da83e70c2408881f301c622e40edc2e50f82076a45cc1f301c60c2445bc1ad021507ce28184fb02260454286811703fe200c171830303e619b407a8cee9137226c40148b5860a0b0243fc2df10fe200a459c11702224572457c8bb116e179c46048ad85d213347bb48ab85ca1f02454c2f7115122961638b4e914700548068d8491434a24173810a91370c0c4114893822e044480c4889897213a2440c2ed05d623020edc00d003607fc44081db113a0252440c115022207fc44081db05ca0722440c11502220b6c0e4802090ef1be444d486f894a0a7a433c11305ae0c346828ef68e7f044c9614257822e044416e82568cc30b7441a429785fe044c08b92ba835f0c240d741ad852e200c0d6873f10ce198443b829910dd21de089811711060ab4968826d0d82220443f81ff07b60a6414a888e90eb0bfc98446618e7e06b414b880309f6003400f850d0cc1219e39f81ad052e200c27d800d003e1434330873f05b2200a39fc73f035b0a5c4018869106a0ab416e81ad115a219c16388751dde24e426a91f912fa07ec43b898e90eb22b40ff820d07b6224a0d6c80310d220d416e82ad04920a5c0fd81ad116222840ff829507b621d20d6c803052e21a441a82ad05ba119418484d503f6218445081ff041a06b41ed91f91111220617482ed01b623ba433c2ed05d2263c43388ea8cc31a440628f670cc121fe1638899061521f60e8863f039121d6440887f05b30b744414297852e0b621ffc3d707fd19863309272852f0a5c43e84d722b6005400f887501be0ee243ec297060e143443486fb09f6140c08b874909ae456c401885b09660c240ed884f103e203c2d882e9053d1cfe14c8982852f0a5c434883505ba21844518971115a134414a8281112623ac43e869b05da0f6c38a81ff0e7d228e430829710d220d416e8803114207fc1ed8295101106b6089811503fe06b49cc81f49143503444cd2010ed9220e08b81110d8b0efc12c42978a061434362829710fb044c43e8270852f200c44c829710df0a04473429782220a0c14b88eb11ca220c34e8b1b10de07fc1ed489991de0a0c4c4489789ae47e244ac4d722f521ee252929c90cf0bfc089811701b6476a41dc4c3270d20763f687748f6b133c38b4667880e)) (q (ReplayFast.packedGroup 6 0x38418c83170dee133c243480b9e5a0d7402a83b89013090c8e24419a5fa10642e285b9100b1ac4353801a9007067c281473583f6038418c83170e69028e0518ffc83f707ec36f47d189ba06ac080475f8b161bbc2808f7a83f720140fd8473107d0236239846912a9021e043808d002907ee3e881fb230e040c485846912e64c3c3af47d183f61f4423e89848fa31f4423e868b10051f4623e846912dd1e4e239847d12bd1d9e239846912ce071c4aa41fb83f611a423e879310ad10d64a58469038e250a0fdc1fb08d22112153c5ab10dd07ee23d847308fa07ea150c3510d2107ee26784a50dea0c6418b876709c61ea43d5879f0fda0a84381865f107e130420b843501821f449978803099e129427187a9062e0c6437a879f03f60a9c2088d3a90072354081828b12090a9e26784a509c61ea476a831706321bd43cf82a70e2a1a6c15087ab0fda1c0c32f831e8fa3231c081828b11e11d9e41f876707ca105c41c83e910ae20b44288833265e0cc443c86710d02463439f47c189823b62345c4c7082e1a2c06084348f630c1c36092a68f4b24ac49f932f12291e4e431847910891e3e20f80d3016e41723bdc6f9082e19f49c08f728ed307ec085476787e220e23afc28b11b5076e25f81da8e8f137c064474591e2247448887cf12491b7e42581fb83f61b7a39fc39900351cd677084b320e11c3e96585928d9b19bc12b435786aa0d5c279800706811af61a081868627157c13041fb8d7a07ec41683130532215c34288ba8d7b07ec41f847510590ebe1f583dc862b1bdc18c831709a61af2189c28b103507ee0fd86cd03f6102420183e50dbe0c24189831710660c5443183af10ba0b24257870e875f0c4c25c8621020a204440280810b6612c41d7878f0e82504a18ac83909a60c520fdc1fb09b2222442e473184764aa2387c5af0ed2458a193c33124e6197c92594510b560c9c7bf41fb83f620fc25a907a83f7041440284b301c21b7c0fd88630dea0c6418b847710ae4b9c9398739052a0a0432f879f1016208443586b509a221120fdc1fb020a20120fdc30709b21b7c0fd902d107d07ee97387410fea4444231885703f6211236fc107104d1b6632f87050b56492a366c40910a10c5618a83171072209c42886cd26a2179c3c946d3896e217a366c83910660fac42846bda21a44b234fc5af23911a4626e91288cef0b547d5467581d24f14065466388b20402330c47d1859193e53383e914e918ae11d928b227e0052309c199055e09040e588b9006a0052303d1f12521178616b93708bbb0bf48bc45db85a63caa2ecc58b080a0e4a2ddc27b05022f92019c033272a031a2d6c21921f51666252911b0d3d039e93280e68b2b17d47b240c985f60b6c26180c88aeb00e49b3456f8302426a006c00d0db1149e00688c88833003420c40c9801a03220edc00d03b507ce00681f28a47003435e4515801a1d7a288c00d0f49143e0068766871b00341c6450d801a1d1a284c00d0e69141e00687308a0700343874501801a1b7a27dc00d0f8113e600686cc8957003433b4459801a19d21e0c00d078110de006861287b700342f0430f801a177216cc00d0b750a5e00685ac84af00342cc41ad801a15d20d5c00d0add045e0068526822b00342914113801a1452088c00d0a21016e006850e804700343d84021801a141a00fc00d0a01006e00684f8802b008c006c015003600840d38297001a059402d88a28037006c006805b041a209200dc00d002a06aa006c00d002a202479383da801b006c006810a8037005440483db061e345c43280f71c45003608280150222045440483db001a0b940e4889d26a50036434801f002a20241ed800d022a044400d8ed31dda173c0828094803f005440481130222062408b801510120f6c28184fb02260454088818b0b260e1400f82971dda198200fc1170a0613ec4048015022604440c5859306be0f6c2848115035a007c9a985d92159007e27d850d0d22005440483db034e003400f83a1012210dc16c41ad901200541ed825701d206b40838824822f005440483db0a1213ec08a801f022e0444434912b1da6095c7768685203d0c3e00a880907b6069c02d42d989f61434348800d003e031408886631c06478c7044297802a04540889015004106be2d883f1094a1f42076c64f1b2901460b48e60802b208c0288831002a20f402880ed10c220dc26981ff281a1db43f687710f2a1dac76a914d0d36212425284e310f6408c32f86d310560c7c42a414d89aa47e2028c051002a088c41240ed80a247d400ac82310b6005441284ab100500560a680ed00a2208c0ff800d002a0c0c0d78297043221940318c9e852f0c0c28484fb001a045400a801b0bb60b64a068297130222c49a2874485b312943b687ed277e213c2d8880e852f503414588dc835f053402883031046003408a801500361bec3a28865035e0a5c27d85090bb6203c42785b1103105369ff80ed9092208c0768105035a2092076c0510a0613ec0068015061e087c0848063106a165439f880880a303b416c8225061e0c340a68113001a0054088881f02063bdc031884700a21df444742d9829a207c1408824829b0534187862b08b105360a682d9021511662848503102a181c076830d061e1dec43380f51dee21046a881dd115d053608180ed05fe) (ReplayFast.packedGroup 6 0x23454584a50082210c536806713c2079451e82c907a62a1c21a89fb043a01a452f888d07d21ea43d5942128463b543f685ed0be2453443d93bf08fa194428e84f10efe1d843f0821504fe1a8a21ac3d3150e0bb42fa81a91eca297c1f680910b9e293c931908e80cf129416881e5147a0bb40788a5f00ce5004a11886f053b197c1f283ed0b560a7452740f1894a1da2033c0f100ce27ec4058a8703ca28f40ff820d138a10d42d5858d0e3a0f941f68a4f0c8e17f49178331211d10d617684a5277e1fac76a914d0e2e1a6c2f285dd053f0a04514406785a21294179911d0bea1fec7b287ed07ca0fa41f680670e0a297c527865f0b560a76925908e83cb040c020417584160bac7bb4041934e0a7c0208a8b2012297c0ba8a8d060e027431090e9097e29e40f28a87240a1eac39d935f14264b6c30185590df23ff48ea80ff23e608ec99f41e580822a2c14f8175151a188425f8a79013a43a42ac900914be10e44d387c50bee29b4088888d14264e4c3d54175853e0104545900914be10e40ba8a8714da48143d48ed5228a27ec1e993a7147905d614f80411516402417285cd0f8a05d44fd81990606087445588b902e614e401a8fbb0cae095c0fc417580822a2c14f900914be1e4c179804115160a7c3e184bf14f2173421c89a709c61eac39d935f142647cc5448435147a0b1c7bb9413040e01f494889c480830a7c21c89a700822a3404e817513f606648fa8a6d150e3b2c1f887ab0bb61cec2d591ed00fa079450982dd24d6180a0f2c9a7150e0b4c27787a514bd05d614e81750f26297a0bac175147a269c16984af150e07941de44af853e05d451e829d07ca269c2e78a6d07da293c900876d1ea607fc10388150c99123e29f888c82eb05d45438745053905d614f82d700822a3411492f88083269c21c856902ea28f44d382d30082297c2778a8707e6293c24787fb229a11f434d801d15110a764d384390ad106a61f485f5284105d64d382d30082297c2778a87053e10e416b822902ea27ec77f8a6d0f5622320bac4e1053e269c169804114be13bc543829d0b5608a40ba83e507e61934527858b211505d617984391eca17d4536404188720104543817513f606a451e8a6d07a70fc42f3942083534e9c14f4175934e0b4c0d48a6c80830104078c47d1511010614f85cf134e0b4c53681a913f608740ba830303320f4c51e84391ef6293c1f6942109c617943d5882f0c8a07d43f68eff238e16342b980f10afe3b7415782dd0386429c020865f250a19721e9c179053f269c4f083d3147a12bc546829f14be1f5c2a689fb23ea2a1a14fc4af151a0f4c51e89e1053e2a2c98f82e10db70a2c50944af87a628f44f0829f151610e44d382ed095e297c77792070a9a07fc39c873b150e3b543d5914d0e2e138c34d85e507ca1b6c4078a88895f0f4c51e89e1134e0b3c25785cb950e15c453644af87a628f417689e1053e2a2c4d382cf08724a242e582e114261cd476a87170bca12bc1f2864903fe2292257d42303fe083432289c50b1a0a3454443d393c20a7c545908b08e64f2453c429f853e1d9c543429f853e2a3404e90e90ab217dc53689a708ca297c21c83d3151214fc271847107ca0fb425743d394da10e44d3830f0afe14fc27183e507da4974527429f94da269c2328a5f059e10e40d489fb10162a1c3f28a3d05da0f4c1f283ed149e2044106829f102b163c4e2481185da22944d3429f83fe1b7c14f864a87a70b3ca1184e30f561cec3f683d290170fc420547e58a8a284c3d2c9a7272229e421c94450e761eac27183e5064e50c20d4c9a7223a06a43fd479387d229b23b4c7af1e3222323b3c5b105a23cac3a2c3f114d91cd639c935f051a29e46378a888dbf12cc39c87eb07a70f4c8e441d78332075c10c87e48c2b02e48a8454d922e4812257ca4f064e29e2243c105134d10d68b98f2f150a11c453c4319820e2a1218bc2291fbd0a7654284af14da13342a6888c84cb157c40541fb84c61f54132408d83f602340718768811b023414e885d0dbe1bd418b84cd0e690c5e36f847d086902360468862853b023436f829d27920c5c23e898a862f0a7426f81da862b14dc19e429d811a1b7c3b38792811b204436f84cf03f6129c18c8317233e1eac27183e508fa11ec04687931242252c4468ecb126a25ec19387cf1309023604681fb0dbe129c2438741053a0392046c6df03f6129c18c83170dee0384267847b08e620448cf87ab09c61e843f987fb0e2e1d140468919123a4f2430a91c9124902363a2881506320c5c36f81fb233e1fec2678717094e1bdc0708473090e1d0490487ab08d2204427187a10fe6207c30a91c9062a02349e48972862b07ec36f84a701c211a42438741241211cc40a8745103e0c5423d87a5127e1a14465481f92d62344498895910371a149974745902a0c6418b86df03f6467c3fd84cf0e2a1a6c25386f701c211ec40883090f421fcc30886eb0cbe3b7400e8744902b0c6418b86df03f6467c3fd84cf0e2a1a6c25386f701c211ec23988110f421fcc40a86eb0cbe3b7440d89192792249240dc319062e1b7c0fd919f0ff6133c38a88198d36007240ac6df099e07ec2538319062e467c3d584e307d248144a34811904e1b7c0fd84870e823b22407c6eb0dde192433785730229121e0fd86df094e))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc26e80f50cc603ec90c82e30092014c0aa842d02ba107491e845b0d760f22216c4dd2432055404882e3085a48f40e8818f0baa170c2be8fb2885b004492480b70c56486422b83c9a63649621a1c1bf046610141e6849708a50cce26e8101056e07442ea84571e4a509215ec055104a142c91e42a3a1b24a142294279883a114a012c2a3196a34146978d45004a09e47c8842c82bb024422b845302ba126440a85d506664a120aed21905c64c6c12c82bd068505569248091098a13841d48453092e0f2420984af044e1904961944080bb49540aa8255024e057422b84532542201424b805d0b860f341c183ce82bb01ac02e917102ba155c3744155839207442e785c30c1608cc4028fb30af60552412d2772492024426282e300aa1424285839b101e07442e785d50b86006c1a788238752208620983c8903f49241718133049a49fc40284568a7b14f48f49287068514f6171927f0e921614341853c902f014c024801124f6063c30585870af620bc91943c9879245041e64343a492024415d92610686173c119481584761b0c3a448119bee3ad475287e31cbd0eee30583bb1d69203e00092c08fdf0ad493e40b58f1e0214246849b0262122c06d84dd05c6066405a86db03a2233c9d981fc8fcb04c41719255069e4afc341801b033a4b8c0e886ef0b7a1644119449b81b206ac285807a811749543c780d9010a036c17180bd0a12142c03d849b073a0b048f4808b100a0494378408ba01e1bb42c28728810b021404542a1882e0a84a1a43e18916107c1f047e19eaa00b41c745858af2161400d426b83320b8c16080010392079c13546638606198a3eec4172352480c26e82e31fc21edc06c80f701ea06ac28586eb010a01ec87091688f8b079c21d47c38d4e177233ac4c9093909160cc80fb2492024426284dd05c6048420f80ad048a1edc3b384530582157c000801b0baa0742090c19924920b8c0658675005a00e436d81e70efa04823d6c497083e3d5494283c90b9e104a3d2c4f30d2e1ba23d1c77f03a11e4e924809109ba0b8c05682c10efe00040e8470580264ea4382477f8baa170c4028455083a1da634b86ea8ecf46944174761882e141c402874586723e4a39ac0d901ea06ac2858ff48e4b13743db84551eaa4a1238ec5e918a902a6260841705c601540548079093a1bf400083a91f820d3c16c87ac8117022c0d5471383320b8c33a8ef5039203cc0dd848b08aa1ad49e846db8332086436d415586a605542b24705a076032a381c24104d51b6e17192aa83af01a40eb4607810a181a34ac5d30d291b6623e847318ed1b2e23e847318d11b1602790008d570b24a114425833208740e44375a26245c41ba43ab872e10941d546a394fe2a0c5408a110b32289a238c47114311976511827b141919664f68207136d004e00980070195191e112880c8c27179c88c42a985ca0aa22ffc5ff102e45ec2448fb50d561a943098615822a4dd2073c2c701cd184e1878f608c0f022c00a45fd813a43a49bb85fc8c07027487485fd8d4a12aa20dc41b0c2917c69a185028bdb196405984208bbb174c2e0801a8bb30b0c03345cd8ac21b3a2e5c4f720b115a625284e31e321eba2a5c227275d0e061c083cc811b19ac3ee808c885f1bf47ae434385c6024492482c1085e074213fc27f0685023604687a28a23023439244f18336140a18bc2d7062d13be25b8403065508f619885d880d3087403440d78be21c4c2a583dc816b08740cc82e30606483c91e92e304ae07e43f780b724f208f424c80b4801f49dc16f823b2286035c007850908b24d0a257c091251d06be16881ae890f48f43654435a01a1e1490a431984364ca214fc229264d0a7636c8702841b0b6430941e58d56060a0bac2e50a210106020820d147a07940ba427f80161082020ca8d0082134c536421585ba049c11d86c4841b041c0bac041150a1334536406785da082c76791448083019c0208a85020e28f410682690db5019e0208a85090e2a2c0208a8500ce28f40ba8a8d03cb08343aa829e82eb0834536817513c20a2c50981e513f610dc14f41e5a71e44720bac4b300822a140ba8a8d03ca2a1c31482e9053228a43aa8a8883cb22544fd820311323d4a0bac041150a12cc1768629150e119452f84d923f1019e18c804182ea07940338041042a278413f8a3d150e29b41e984a32012297a10ac04100ce085413fd0b7151908560f28a3d058a172c0bac067008242dc54692ef0082019c0818a3d02ea128453c9187041b0a6454441758082040c51e89e114da03c44fd82c502ea297c44683e90f52508c76a81ff041a45344e2869b20a20a7a0bac0410f96019a078c2ed058a44741018ece80cf010454584a500ce2a3437d830714da079451e82c901e22a1c40583f109de27840ba8f2b14be0b8c4fd85ab012249240cc8ef50582074410c824d138a0a3c50940f1951612940f28a3d14da09fc52f888d0f561fb49df85ab10f6197c10a89fb05920bac1f48f77040e271407889e100820a2c3038a1284ff08544fd80f113c229b40338a8d008202442e7827f07ca0fb41e58a4f06660cc41e08c7484ff03c44f081e5147a0bac54582c9094a3ddc0ff8207039a271414581271425085603391f5151903c65458a6d01e2297c0f28a3d05921294175820310de25e414e8f7680cf) (q (ReplayFast.packedGroup 6 0x7460ae829905162f6207bcf0d016d02d61498bd281570c1c2de85c903e5015658e8287161d004e02a8013148e03cc05440558156004e0098055016a03dc0e8424588fa299207bc68b25de03dc251828b141907460098055016a06ec0e892ef280e03da0e8c4c7090219fc92a85d30b824f942ee88050af21bb20d3c28b13d903de05e83d304e902f61458a16816b004c51b84cf00aa4bbc52092050f523b543c880b5143e456404f8a390bce204a05cca1f016b4d6c51c4055817a015452380a98516287202ac0bd00aa0ea4054801305c613740d384170982480c8d4849d016a00dc34d80b92692114406c80f70a163cfc16084ff048d069e02a93e481e71cc40aa40bd80aa02a498793e480ab02a402a80bd148e105c8d48154817b02a402a930f082e004c8d480b50d361f7205ad3fb016a0a041458a06816b133c51b8a1f14720bc47b1888c80ab0154042408b94ba0fa4535408588e62a0a02ac4dd034e502405482e305da021404586b522b20bfc8d480db0f6e122c80980550c0e0f8407992710072066438981d103fe0a9a045d4090152022c37785911371022e042940905da133c0d380a900264fec171869b0e2a1fec40087ed0e5e4efc43d940d0b56197c0ff92870de209149b4808a810b069ca0480a900264fec05e9159016a021205ec0a9049a1ad405e424d834e5024054801327f602f405ac2ed099e1a6c05a8714834f11cc54040b590021cbc3fd87ed281a4efc43d81ff0b56197c8f789b881170a2432c4085834e03dc0d380850f6e1374171808b01e6122c2468451093602d43f241a78f6e1374171810108ae06dc14682b706a2181c079807b0a1103ee2668a76817b1e3c26e82e301f603d422b828d08aa015424c860701e602f428582c104a21baa054c1bb0152004c27091590542069c23e824c854313043c7925f245202141508606851b122c8594279948609361408a2e8153093400981bb09ba015407a9203098202a47f080a50cc6016c3c7919d1f9a1f0213ac28b141d09360dd80f50d2106ee239847d14fd057614385ba816f08ec13a40ab948e017614c8a9e8027402400940258baa170c00d4013804a492404884dd00ba02dc009920301721cd408082b71fea016c1a9835104f2506a009c0b700ba00948ac815d015649240098f3f09fe13cc358876881570244012915900ba02dc0ae924900261374171834f049a02ac39a8447089e00b401c828d1e6a06ec467428da8121bbc3be8591051626da126c34f2492137404884c505c6040415b877f0e4a074422286a70ece006c2c285390de1057623986a2816f017401284dd2492024490c9277016e1cd408082b71fea14241a893e480bb492404882a300ba009414693e524920244151924922b213749de90eb01220b8c12680ab0e6a03dc0ae42bda4fe1612126c4dd01220b8c1268453066a1dfc942405d851a00948ac84dd2492024426282e324ee02dc39a866302020adc3f78ff500ba1422146d41b2492024414682a3a40602e439a8690851b00948ac82a3034e492404882e3024209ac35182bd01561cd47aa802d07160f94202942108e20a347cc42bd89ba114c1268457083a107c96287e0854700948ac924901220b8c90c9277016e1cd4199812104d6506c09392490122009426e80b724ee1cd408082b70cc6486426293e90d960f4c1a193b708e629f2135ca4702ab0a045194121894a12845404025a0120554012812105461374270924901ea0244262826b0d623f843d68454854703d41a7826b81f6492413c870504d6066401c8793019509e626e84c5082e1f743b3876084d71374924809105c61c140cc87a2824300940aa805501ea09ac0908f3f0abe4d22135c4dd00aa49241718121240602e499793490cc63f3c32985d527ae3f02090c1212491009692480f502aa024417180250072093626e869107c2114a0d3ca47148a290c50f85991411009601284e1249203d40aa8091098a0b8c0d386910e0a1a4426e819903a21eb42ea85c3100a116a122c9b7051626ea0d3d24901ea05543488121848a1c12056c39b00b5009692480f502aa0b8c07d81a7004a048400080ad058206649d441a789ba492404882e30d22115c8098453277a457c20f83e102bb49fc2c287e0804b03d40aa835f2492024421e84dd01f6048420f80ad08b64ea417181a7033209ac0e482c1075a079c4598024824349240ae9203024249c20ddc199043207220aec6910195055627084dd01f60574804815482bb492405b927705c60af20aad249016e49dc26e80f50cc603ec90c809105c6055400081270266093440781bb103e423443a850b0372012415182790e92115c3fb855324de0e446b989c907ca273c4da816d0469055692480b709c249dc26e80f50cc603ec04884c505c605540ae83a9079214247e0839b0b9e20821e4c0fb01ea05540ae9255249202dc93b84dd0cc6012402988170efa273c4da89bb138226f40b685f507da50820aed25509ba492405b92770cc6115c22990130d62126429e4155a49202dc270927709ba03d433180fb2432024426282e302aa14242858fc1073648f40e485ab0b9e17542e1801b104608cc0b2868f0c1607fc0d3843d06be15f40ae8565004a20549f486cb0db22eb4437913b153105760ff815323d61b545218a9d175a21ba0aad249016e) (ReplayFast.packedGroup 6 0x130415e8aad15ce1656162820328450af625187d7057a2e6a260c2eb094613340d4888d0f561ecc39d872f1d922ac4247c2032631120655d8bcd057b133c27187ab0e763b2204dd0b727e101d651c85d327ce01d404d8595175d026e00984cd0ba60236522856913ad01d623c8661011a174c9f384cd057a2ebc6128c2309c61ea43d58ed50fda44743ba8c2717be004c03a8b790136307a15ec4cd0ba64f9c247888d0f523b5401084810579123e04685d327ce004c52293e900ea133444685690f562e0440e8b6480eb1bec26e8417098212749148075013902362e993e70c0e1b442478bb111ea2b2c61784791862133c1798f652852138c23985ef0be61eac39d87ed24123b748e4851d0ca20232247c6070ba64f9c24780130c5611e42cac595184d18ae26684dd08f218b420b8657072e2b446218b83240e1ce476a87910c5518b6239862c891f13349f38baf1766123c55b4657899a22343d487ab1daa1cec88e8ee115a518b62ca8c388c570bcc2fa871907ba1a6c8a346078ba6008451c8a3708fa2b3c620874b17011756a0e920725d62df22ddc4dd253645642f285ba8ba728dc25185d30b461064a0445d3a7e2004c85b84e10c1610442e985d51761174e4f882310ba6470473f45d5985608d461845d38bd617d461f45bd85c21a24385459585e616522ddc09f0e49168e23e8a428aeb0a641408b708a7b0a645d14499894a1aaa22dd0b7021510ee53889f70bd229da21ac28113a90af615e8bb287770a6462b439d85022dd215ecbb116be0af45d74375853231921a2d20713a10bee51b83e914710af62668568854f3ddca1180fa85430e74a1642178a12085a13bc18b21560642010c013274e0082106c1990419091e26d929b0d821bb20dcc0db0d824d220adc47d153d00860098179004105262aa8450827b4ad42d140218e26004c16b813d217e05240dc8417097e3c7c38685c100421584316815a83730524389813d217e004c0dc92a122b203d496384dd04ee0a9a0dcc713027a42fc00982f90aca03d4809916a82931c4c09e8149048e03d49639348829306ec09e871300260b5c0ad82f51fbe1ad41238053288e06e40a44247a2b2056e009813d0e2645ac0ad8011000e0be43e841bfa2d615920dcc0db211905267ed87a502bd04f617d813d00260c3415082bd0e260b5c0df806b207a052430581b906be105c0288147070a0dfc2dd824d22a23e4c44386d482934d5c26d8f7d0e3e1c8434b82470292426c21a41bf8e26004c1ba81be857b1c4c23e89ca854304f40dd41b98ade00bc00887d082db00c41a2413d80260b5c9588013038e1c4c16b84e1061a182c0b681b9201204f4208824d1b2a1754035853d057a1b9431541b98e26004c0e3816d0c160c3427081b9037e01ac29e85bd0822093426e8e5f0d2e05a484d8e44837f1c4c0b6801305ae13843be92c308b614bc0df933d082209346ca41bf89c20fe420985970aaa0eea0dcc013038e1c4c0b6860b061a0b5c0df806b03720dfc150882f0b0a13749de42a18242093423982a0837f004c0e3871302da0b5c22d8d6482db05b4804849883731bc4028843b0a72181c93f413d837e06e409e870b23e605cc0058656893327244da89bf139e128c24c4565a2b24b64353453d869e15e429e416d939226d44e7816d1f3608d229ec6b10ac90dd67be837525863e543be445ba58615d43be42478e3e091c39043138d220c4c29e42a7854e116a09ec6f9037e06e42e9813c8e4b13348934713a712004a382c5830035174e2e9870a85f73c9c00941f385f607ca379c7f70ab23fa2106c157041a0b02351c1590d451bb60f88270841b090c0ac820c8db3055c37946d5a0fa115a35dc52926c912262448fee8b471e1484d825c80f301e42d1459d89ee1672353d15925461f42351c6c304e110ce20b84330d2e0192219c031005a10ca34bc04b009e44a234ac6bb0035114e0b184528cb3035445f4657a7824382329c01900164ea43e845dd8bba1bc2315c70b0f861baa037c48b091201ba2eec3890bba0e4221dc6ef08761bc2303c657049e1a5a2eec03128790146028817102ee38e22eace4502ee05a472d45d3849e0b0215ec5790a2a122c8d486eb0f6e19fc33790e1057916f6997882f0a0d15d62ba81b9101d16ee7228e5f02d22042028c0511c8d1666868845087771f1c1dd457d80a601240c8454b8912124c1e7453d81ea4d22285c7e9201512be02490bc8943192c466860e887714e440241cf900a1bba0e4c1cf0a6a072206ec15701ba10ea24dc5830a9512661fb8234890344745234471871200c41c8444589b645ea216c48b24350fc6341857f0de10fb611392f687c30ba417589ee879309141f4847d14e50efe53483e914ed0eb6346874485072f14141942705fe4c021c5cbc507a62f02141cbc305062ea21a9d16f0cc50d461df932e8687267c1f689a286674d24172c6b10ec10a9e172848b083a1c3434a8f1e85472a0c4d88a1d27222a82150ca8314fa08d44fc401380264fc2126c24d07e20fa4531424d94e20fdc52d415d8df6066445a401389c20a8c00992190541004e126801302ba43a2144c29927c1091e35b86fb0512091c93f8522854709340dd428d85022892144c4f309ee13d41238f86849b11e400941d18b4a4eaa0aec6c1016b07440ae80b5180d))) (q (q (ReplayFast.packedGroup 6 0x85e009802113d6151401084a3099e138c3d5873b03a3265490489d28353008426d409b899a133c04d40b78026036c0d481030cc2106405b81578d46045a05bc013016e131c37c810322b2029426e830302ae08840a781d1093a105c9f441d183a218ac1cf41578206290c5048291137502de1739159014e029406d84dd06061e3c11d8157042e142405b86631ff200d4361811104bd198626684cf18611066081808c835306a4270810b05b6004c1118fde83531384085801304460a940ad84a3099e138c3d5873b035215a490389ae854b3f7c15792a8835300844ca873b044600842519209064a274a04dc2a5173501d603a809b084606a420c84cf0b2a15a43d59201154d0a96573846518e506d61628eef054a06d232bc5330a6e40a231ec2ed0edd18b64eb89e526a227722b8c5e70ae118ae0d081f4841b000410641578df20b9c17e823b0582067c7fc815902ae04442849142883330a45bd8acb083211946174571813e15c2303cba10a9a31fa229c5eb040a06ba0efc2ef0286077a0dad207010206d2045c67f24aa47cc22981150c7a022a229c67f24aa47cc22981150b1a022e35886e88027022c00989f48bab175456d40138026022c30384a702062682303c013011618ac316810309ba09343038a5b099a195c271462d811618ac52d82830a8e298a303c2f30c0e3d92315c08b002618ac31681c714d1195e3d5873b0506299c53489a103b6005c52e462d81160912315c08b0c5609142398a5d0832299a315c08b0506004c08182d114b6268488e91ff0ff5181e2fa871c8bab4f2456c408b8c0e17541f4808b002629d423281031345181e2ea85f387d200844ee41b9894606e22f7c47d08e62e722eac0210116175450189d10ad213344fb45d58116175400981c7004217bc07dcaa113d603ec2b445ef8042128c26782f31eca17d44ee856914e917562ea810300251756010808b09b711f44f38a9d08ca26b21f9c55d24d1022e009808b07e64f249f2445385b619fc8f99297264e0ad498643f3811617541f983e908fa312a1e4c47b08e62eda1a2c45308a108d64d5920713c9022e0098235068a4f240454345879208d600985d52792136c2518103004208d404284cf09c61eac39d834509460bcc40c94288bab004c081802109b6128c0ad84cf09c61eac39d85d5068b0d144cb45d58946133c27187ab0e761ea476a8021223a16ee4d1920713b916b64d8808113d508d625184e10c16104475a85ad099e138c3d582350e7616ec2e9c5e713fd16b62e985ac846b1eac39d87a91daa128c88e823515c2481c5ca45ad8b5a2f3a2e9c9b113d6235c54d45bb9576481c5b045ad979a2afc4488b6289b7004c26d81db038e06ea2cac4a3111900de24b80368ae30fa4392425384a6203a2a3c4cd10150bd617a86768a7b0b142b8453b80420102287c6a9101113ae1bc905e898301248064499833216b2241c6e50f710fde17e880687770bf42874037891a00da1bac3710a8d059e0b384ea850700844ed401386ea0fdc1dd828300250fde1dd83bf85322992141c4790042296c4fa8283077d0dd61fb801307d20eec01089f714ea0dd44ee43f780260fdc1f4848314e21064045c4730115120e1e4801287770bec009438ba23a28e2046c02101190dd6175853c811b023451b41b98ad21ebc2da848521fd06a65c28ad308ca309a04dd3e7184a310c5688b83099e14ea03ad3e7013601d426784e30f561cec0d48aa70ad22b220d4c4730baa307a04dc473186d01d62398c388027026c03a81a90372004c14c8bc305160a045d287311751004e0098c5b18b2126426784a503fe081c10184e3165e2e343d587ed277e4a7414585ab0cbe47bc5f94013899a004c1ba84e3094a2e440788c6686eb1ea43d98ed50e5e447415e8b92837306a403a837505022ea40dc8473177d0dd60d4809b00ea004c1ba847907750dd62668375094a0b2414c838a86eb133417584dd17220b1410182bd06ea3ddc3b586ad08be120c62f87910bca105c8a383dc87170bac7bb820308f22e3a0d4c09b00ea004c1c581a909822d845e68bcb099e15a2260c4a3099a13042b4828116c62d745c5828b05fe036c34d90c716b513062f7828b174e0a643988bd08353128c0d484c10ba6138c2678a76898331cc2ca8b988717004c03a809b071627dc25184cd111a1ea43c885bb0bde15a426045ef85022eaa1c5c01300ea026c1c5829908f229ca2e9c7ab0fda1ebc4ee438b894613341c5888d05920b143d487910b760a045b9453d840616d443744c185022d72247cb9718e21194571438b85d6128c266888d1eee1ea410187910b760a64140847916e1069e1408a2c8137026c03a8013034e27d45348a5b050703c44ed41a787160a0c03a848f2532069a247c0750716120614c8a008717128c1418013013601d40d48a77099e138c3d9872f057a0a2c5b4829925322e5a0d4c4a3099a06a444687b30e5e0a2c15e8b6f0a7a1cc41ce42bd85d6123a141c09b00ea0af42408bbd1572133425384e307160a2c3d487ab174a3b5439d92e7050610645df4481802612045558ad701e22b72240c4a70902316c2ca8b8c89030b1c25382eb099a138c7bb87a904063b5488e8b92857b026c03a801309460af424084cd111a1eac39d8ec905162acc14c8281157a1cc455a42bd8946) (ReplayFast.packedGroup 6 0x1e54253847d08d211cc7658f6500820fa654b8a7d10360fe2185c4a715422a6c29f8eca85cb0b9406e42eb86a2292a172c47308d211f423d804114d6292c40d8a7285c31a140f942c587d243a2093d06d017602cc81240a385c20c1c33f81270e16027498f80a2840713743428333082e206c17285990dcd03fe10180ff0901080e10180ff057b0a6450c4203840603fc9ff81bb0d16422a101c0ff04060084845420385320bac54e89e704060374332865f0376506c997908a82b717ac0d741218d0a03043b940ff81ba03fc261812121ba27b2090c0ff057a0374222900905d6082c18484e102b60c2c3b58ed504ce116c50e40ff857a03fc09089ed058a0f8621a89d0858b1294314841907c1048625282eb077a18a43b8879508d23b2c29d89dc81ff286c15e80dd0c22280c1628aa1024203fc07d412185d6082c9f1830b0ee21e5445289af026a4c3c0908ecb14e90b162678067058e4f8c4d7853b08ba486454042bd87e60c241fe82ff08ce2a6450b89ff0df208ec170867f0172037438891c113ca16ac16282bd236e4c42233c0dd06121384450841914350ff61f983fd1532111450b43fd87fa03ea222c78701b90ff606e830909c222821f9c3fd07e610644f643f387fa487c06e83a10da2106450e83f313a610d6234853a87e70bac1f944198e6204d21fec3fd081711e409a43fd975a0a044f7846901ba0e84368853b146627541f9c2bd04061dac3b8866510de3b543ca851d094a133c88e942709c611cc328847b0cd61f6c3cd83fc87d31afc35c811307390f6e71e90f9213e43dc6b843bb9ffa13cc78543b1896618a21cec3cb1eb60ce439f43479b220dac6c5431d80760d0218dd24728790c0626e877a85f7448c3fe40e78962039a174c3011eae431c1f9872285870bc426983dd26661c641a380410d361142153c2fd029e06b49ce42a587b647ea148c40926fd07962fd81e4850712c42d98081240e44141d842478af64b5a0aec2e302b909161408a3682231bec170921d063a43a42d386bf07b604442de853524b103fe357922b0ace157411d83010df603fa11acefb0079089694b82e10cfe47cc11d85c50b724c340d6875683e70b7417f823b22864d3412c927f24fa094c0d681f2842f082c54c42118532279a107c48700ee069491883b883374754304855d110904ce11291ee81ef0b5c07b906282630a144dd412785ba1bec33f91f327a617043cc40f7824e1bec16e921d03360c0411d927f026604c41ed8503245603dc1dc417382a63d5a05cc23b05fe05cc0cd82dd24fe02e20f9c4f1212507461498a428373140c7e541b58442053c461852721f6200c0f741578db6149c24c413588d2010206ec46901ab004c02040b98cfe49f49a681ad0a06431a05bc6ef04de09b42c6857324d101d63b586df2631004e03a815700260a04511401380ea055c00981b50172035405b829505162c1a06ac6b505fa0b7c1dd823b24aa42d406e8ff90036035427c9315026a005412c819f04a5055e0ab8075146d06d60ab93f083533c6c76541578172071c03a8a690172055c03a81a90206093426785d50506268416784e308161eac533873b27924bac52e41a982ae01d45314157802602e411182a50a8a01d432e40b980ea0912046d15901b61f149c240858b6608440da407580ea0234042824c811b01d40099181002601d404680b902ae06e40d491588373128c14c82c5152e29cc51782111159055e0098075004202e40ab8575035303d41234157804245642ba40b98352008404c808d09c2104403a84dd0026042c05c831d03b618040f986570f0611cc23e85ef0d96465c57440b982ae11f405c4157932a277426685950f561fb44f4869f13c902e624784cd0ad2181c577408d80ea0216222801280eb01d4042808d07d20a32046c29907d229cc3988274810b01d40098085011a02e40ab82c509462a6c519821105d20a9a0abc021073902e614c8a9f016e0a544e7408d810a01d425184cf05da138c3d9872f011a02e43b781a6817301d425180850171023603a84a30026036c04640b9899e138c3d48ed5061200843164085810a01d400980b902ae0a2c14c8281145e4a645034157810a004c03a80b90946036c0ab808d00b9056e16282c313a502e601080b902aa128c26784e30f561fb421a87af01f70a0451840b98042128c06d80fb011b2e2c34d828b052a424c8be89b6810b4ffc03ac075049a01d40468084816f036c18d408d8206128c5238a41099e138c3d48ed50f2202e48ac85711471021604680750946004c05b8085133a2904330854c810b004c16d815b27923c5c04280210946133c27187ab0e7608d490385b31326083c23385ba82b7128c0ad84cf09c61eac39d9207013502de37c802113ca275c4f584cf09c61ea43d58ed50e76074405b89d526b6277205bd15901b60bd40f68780811b023403a802109da02dc10b84cf0b5a06e455042178ad22a642a689ae816f26544f489eb099e176a03ac013060601d417d8223020620342f983e90c9e11944d14075816e01d410b8103011a4a6450f825f84f62822046c103148e040c267808c842f01d40d4c1030b4501d6009830300ea138408582231019026e23e89ac80eb008405b84a3002606a403a8545042e097c3d5809b09c5097e39d87ed240e1ebc560827b1589)) (q (ReplayFast.packedGroup 6 0x359405180390ef901be0288249002e138408582d500261e1c0b181350606036403781fd025a0582037c6e50ce61a0c15d81a10bae4cdc33485310aaa403c037838082c7004c33986830492005c18182d50f0e154444d81bd220e19b41288d651fee0e1c1c283ca8147064459b40518492005c18184e102160b5418880a3014e079c0bc80510ade05da051c249002e0c0c270810b05aa004c0b19303034a1ba478280ff24a6028c11f85cc834b004c124801706061a0c33981a501464b5c8b240a38492005c27081fd0576028c06741a5a5261bba0b1c0130de2004c0b18f370ddd058e0b1804b213601440bc416380261a0c07c84e10492005c96181a51f021d4406792c306061f440b194410dde113c22483c3071d069696180df28820cd41c7844f0ddd068e8e8825c82d34d3499b412d8af2441c2ab81fc81cb04b495640d582d2042a061c23b05aa07843c0401388d2004a05dc16927e1004e00980bb0492151400b40bb81aa01040098249002e030c07280a5014e06ec05d81a281cb030c00982d50492005c0dd80e5034705a403583f91b29030e124801709c2068c05280a7082606ec05dd33d018602ea0d1c01305aa092400b84e10376104c072c41706064c0c06980d909ba039499780c3075a3fe433c801b09f610520cdc39b0fa106465a28b410a8e2bda0bcc473138502ee05d801482ef0c440f392c282d30b5478b4163833e3fd2009c249002e13840208013026f048408540c3882e030a090c3030f1e49dc22c93430fa103fe27b84f30d9d039699e8251265d0326864801a81474b0c0289251268d025e7948344802f005c4f680970146005c06e80c513fe0f843c38a03094a00f416887f30e5a040c07289968147005c04b89ed01ba028c062c47d1401028e0518134818311cc4fc40a385f20b549b88731037e080c1e483f10b16101400e81cf0de2140437f86430b4e0b0412780511369025e00b80ff13e100861ca84dd1e99005e00b8021006d01de2a38a0e8043008400b80ff033a2822010c021002e00de23e8a18804310d400b8037012e03fc504802125620abc03b86ef255e4aa409a40778de24db40514021802e00dc04b80c100421bbc0b1847308d2284402086b51e521a42010c077002e008401b80970c16037407f8a0905f2063c064806108e611a450880410ca6031499e40c989c20fe42098e5f1d6a07742578df681830604051c6f12336359204bc0170b22024e23d8a0a80ef005c07f804d8206282201bc021002e08bc02689b7006e3a140bb83da809b008400b90f9045e26dc01b8e3d02d239546c2804d0f4d008607f8017141205e407f801714120084029c7cf01b900860108134806f08044e94021804249c48ac800701fe005c5048037045616340298061005e09dc123819280a716341158007012e06442908fc31e521ccc7888a0a806f03fc00b8a0905f215944db8037213e01ac2c58050806f1df487c92c28043008407a801309ba03fc00b8a0905f2014c9b8822b0b1a15f415792a9006e1d7c0324053a60a04dc4db877d22d6234c963944700a6057c45e87a48043004c07f801714120be43e8839b09ba040406c915900424dc411582b100f600dc3af900a806f163411580970322460c9768f348043137408080d922b2005c0df813700c61df44db401783be00dc00b8021033a0b5443980c080e726bc4ca89a308a626aa00bc0dd21d2137c0648103033a0b5437d809d0bca01cc0cd91d50b4a4cfc7a692b1038e4fe40ff8121014606bc03b81a9002d01ce04e810305aa01cc95890e90ab20b540ce85f703f61adc08984df02061d4c04981ba80ef29cc53a914b14d501ce04e85f705aa1bec11d813b05ea0c9403b8073034a1d4c1dc82c5034507ee2ac8307041d024e37d8f4d0d6e148c1cd839d0d1a4c9404941c793ce26544ef914b13d106be23e8a968337066c2d382f48347002499b419d838e04d2090c9a3135e26ac0d78994814729ac53e89df035e2a0201bc1df01fe028c01b40c1860e027487491d50ab20674243403788d21bec26f84e10216010400982df27d2030499e80371e99028e0ef80ff05ca138408581a3014604840adc43d1865028e11a8a390146470452289d702b629020d1c4e1021608d405184df060e010429d830b00261ec422f878f0d5a08c48e09277098a1f541dd81fb01b203d40d580871fea068c1cd8609079a0f3c965841307060642172c1df09be0ba407f82e5143d0ba635782e8861701043d88a1e85cb03fc0ef8235046626ec172820914810b960a182630faa3952133c479008108d61f883c083bf0b9407f81df01ba130c86e809b020603740ef87870b45077e0ef899d0b4604d4987940883bf040c133830b05aa0be409a80210e62268c2fa911d0ffa265411a899b0eba4dc40ef899284cf040c04d4235935626bc4ca823504cd0fa64d589af007a2652185c1031361080e26e82030dfe0e647a642e581fe0b9406e830b094e0fcc17985f5223a1ffc3ca8ecb1eca11f4234847300820fa43e785c714750fce261847d21ba2a7a185c0dd06160fcc2fa911d0ff61ff43ae847d08d211cc29d804108f60ff439884191476206c51a441985f20b549b89201146227a40ef89cc87fb2a740dd835128350fce2398a8308fa2a7c234804108f6206c52c430b86160bcc2fa911d0ffe) (ReplayFast.packedGroup 6 0x19c44d185471356101411e807304ae46349ab81130c45004e01c801708d211cc23d853b00822bac56a8aaf06624cbc340867115ca01a4576840504ae4634009850680d3105c29e91a904f6035201ec08701ba01a403b8039007a05e41514089810e022406e847d08d20ff402040898072026a043c04d010e005c16d8f1727920224239827b051e2c4a044c01705b63c5c9e484e1270a023410d80cf2796037400684ff09fa1acc0ac86ef0efa16148304087810e11f413d8a2e810f013416d86f908d20374261804103761a1c20b80db09ba12747f083990d861a5203bc03d154101a601c803d1361016e43882fd03320b5c0a282c1011e022412084590db20052026d3f1007300e400780dd009a016c23e847b1432021c505405b8072003c028c4731421013601c800f009a016c4e9404d8072003c50b8051009a14f4507405b8072003c50b8051009a0c2406e801703ae286c50784a507a5014601c800f007a2872026c039001e013201cc28b0206502400b80dd007201a423e800f1486021c028827b036a287a028c9d713761a64035811b1add00e601c870108d214ec02840398072016c0ae813680b7005c01c805b051e2c7c0da82931881016e06e87cb007301dc02d940901ba291450f804105ce00e413e8a4280b701dc048800f01ba005c522804122b2029c05280a3017e016c32c84588147037405682fd01ba131452280410d6a456406d80a2815b00f42628a45148201048c2915709ba436c8c985d11472181400d8f6d076e195203bc27b143e037400b815b148a0b9c05f868703a23dcc2df81ad00ee0a3c4dd4091820600f452340778a4e17c48be405383320bf42178257043a066417e842f026a056410682d90395005e048847b08d2005c06e805300ee280c020835113e502460488053132d005e00b8053015a4f2406040ad80a60312048c103002f014c00b828b13e101de02980c080e745449ae823c80a702b400b807300ee014c05880dd099e10e405d817708d2138c020847b07ca064488e87fb0e761fb4a228343012226ba0c8c9a305d629d20bbc7a90f563b5439d911d288a268a05dc193288a1ce476a911d08e629aa058c10300ef01dc056801701621fec39d944505162672058c28b017501de0bb807301ba02b42678017016211a429d819100ee138c23e847b07ca066c88e87fb0fda0a2c52280911469066e5398087149501de2528077148a03c44f4419182ba01ca0bbc19b002d02c63d48ed5223a0a2c51c407382ee01cc05682f3002e00f423480b108fa14ec3da87fb0e761fb4a2283e903264f244d64177820601ce03980ad05e6133c00b803d032202c4a2292fb0f6901ce01e80dd015a0bcc267801701621ed43ff879505162904239807308fa05dc25284691486291402082e70071066e1459408832711cc4d24191933a17644d5417794fa176451d40b18bea10ea056c0ad016205dc01e80dd136205e6234804106a211ec52c417788e600f4541415d8f960372056c0ad016200f400b8aa1136210e4029944515361cec3d58ecb14ed02c608180ad802e00f41458a4681230b3414e4077894a29d201ec0ad007a47d400b403d801e00f2039cecb147100f60568a1700e600f4056807702ee0b8c0ae80dd0122137c0cc83050df643a404e80b10cb612ac0f581c8807b05dc06e85fd007a02b415e403d807a02b45044177815a005a07cc0f907f102b614580ac82d311cc4ef40ad815a00f426f915b02c709ec50f40ad85260a2c01e8a4280e74fc401ec073274e00f2039c073015901de4e98077143502b6056819d08fa279c54e8a970a8e29ca01ec03d00e71d1c06e403d833a05a4056801708d214ec0818163007a01cc4cb403da88a3bc43a089e70fea00f20b4c47d033a2a720b1c9ab1de22a5a056c103033a014c8fa8017015a0a4c4d640ada3ea005c07082cb08d2010429d8f7d288a1cb40568a2f0472280454e89e705de1bd415540ad8526005a043c58b080a08f4198841b0712013c0438f7f015a4d8a09ed1f5243e0f042bf809d0bee43a42ac822b03261bbc3788539061d04de13d8c08826b0874784412d800e3cd2093c2b12485048613290e881fb13dc15340d789a6035a07cc3e5064e093206cc08113a901464eb80511489035656293c91585030e21d85f50ba502ee1c589f0814722f48be827104de3c340ac82af0f92006c33d909480a329042a38a388027044c2eb90c8801f037412480170026003c02881350d0a0c0c26e881b024e0ea422c819b1e9901463428706807312fc180400f81ba04d41248017001e15142708136801f003c2058012801f092400b80130072003c27080d5002613841248017060600e4028800f84760c0c16f800f00df3fe427c4051847610dc08582d506223fe427c816904b2000406140398492005c0288249002e02ec01c8249002e014609081348073092400b84e100720c6408540398492005c18184e102160b541888051007203f407a81e703c605e4037813d0efa094c6b2406f8026092400b83030d061b940378457026901be16a850d06b20b04127877c8073092400b830300724c0c09a403980a2138408582d50026092400b830300de00e40b482bb03fa04b402b8160807303e41248017060604f4270810b05aa0c4400987870492005c0f48f0300723e043cb403988e6)))) (q (q (q (ReplayFast.packedGroup 6 0x15c047800d000201cc03b80cf24e616c432f809301ee016e14380be80af023c00680770136015c778801680af000426f80730e8e076c053806d010e10441f58e128003016c051808f001a015c05f809100e206640398001228a1fec2e380dc80030004192405b80ae02fc038819900e6003403b805b0ff645140008293064a026a02dc08f095a003403b873b0fda443c00b80670df20be4006807705ea1184020915910ea4fbc0f6903280af0654006c10b00b6015c006808f0172026c062807103320be403980bf01f2005c32381a481f30c6405d938f228903769008016818b02fc9d081a48173015c0cd405b801a042c17c829f0bc204a202bc10b001a023c90f831700e201cc0cc8057002e48043fd914501760f1c2d5805b01b9019e904809a80af003417f80b90c8e04a2006c0f9018a005c006805700024e1202bc0f900ae01cc0498013243e04f4038400d81f2031400b921f00e2066402b8073011e024c167800d00ce004a006d21f00e217a41798205032e1bdc17f82cf01c24f2405188d725d6029c39c800d0eb61d8c3598140818b024c02b80730b62031207cc0bf022603e209ec53d010d044e02b80730126023c089801702160be43c380a7264e235c00041138b620f1a02bc10b027a1a6c089805702521634377405785f2151416a87311eae431c9b8804100ae057c976868508c6028a089c2f9017e044c16a9371034904f609e80bb0a8a026c0a1819b84f602fa0a1c545036a04a209ec2f9027a01c40cc808f05e6050c115880d264e005c04d93610e723b540ce87188287024c09e807105e6065c0cc86f7011e0b3c070808d028602fc0cd87190ff61cec3b282372552010423180a327923b8400b419b827a067403841438402065c0cc8143033504f6085921f027a02fc0d2c2850119068688e80868337066c0cec5f5010d066e17982fb0e3102f625980bc8117022c0098281017d066626980868117005c03981130b8e028c05f84630082022c0cac28700ed025628187030029024603b829301350226048828f05260222048c091053602520c9c3a51ef2414c052419180761af20c3c549206100ee0c3803b1ecd05e60bc8e0506e238320bcc36b06c6381a0bbc5770e0905ce0728ed682d30a2413c416185123b320aec58d00d505661a3837306ce363202ac15900a9056e14a829b050a301a0acc299052a0a0458b40bd8b5e1f6434f40ad86aa447c2ad818280e702b40398a99020e290414c8a9704d202f2039c0730eda1cec0ac8ee11355056608280ac80e7056c54b8159148202b40398a9b0eaa069a039c1591482069c0ac8a4105da50340ad8a97015a0a2c14a8a171392041439889ab00821344039869b271e1c52039c23b05fe3d5c1fb8153238204dc93e807282b7056414c8a408197105c20f80ca82b3041c0564157a1860ee409cd02700b24104915413784760bfc16e81f324fe49f433981ad02e61d22095c2ed0c25046e2018888823303d40fc406fa1d21a9404e85590c2a0f02000c13701760004046829b02520a1403b80bf05ee0b5411d806f04b1000610d8001220204e41118119012602b408d85b1002e0b6c38841198002086c87e81391c2d00060008103011d00060ab8017044602b410d80930256428c000811903fe16c416891c90fd61fc476a8759036606c49d1807d032a029c17a83cb0a9602fc1f287f90bca021c9ad917700e1055e0ff811905aa04ac11180ad0436024c7b79157014e4bcc047412b8232088c10d81ff011a02b40498103011e4bcc053812b0f0e051614d80768257459c00390f10a6a0004985812b01ea35a2095c2f70b9604ac2eb81fd05ea058209bc21f020e02ea095c4f3265904a604d828f0119046e2769173014e024c2d980ac822702fc07cc27b0135037605680170b5e029a06ac0770532004a067c017018b0f1c04740c18b5e0f1a007c00f07fd02fe0078a2a8177003c4fe40b1801e0fea056c00f151d029e0078a60814b003c20040a3801e29ea04dc00f142902560078bfe8127003c4f14091801e2c2a047c00f1351023600789c68113003c5a84087801e29ba03bc00f152101c60078a9480a7003c52840358932149c9cd80350432014c09481cd029e401c29488c080a7086401a81992736053c17e805304ae10bc03881c5253d01c624c80a5043200d40e681292736014c12b82430371014e2e4812a806b055c24c8035038608640a793d5031100d624c80710432066403b8053039600d404a40538b92014a03bc219273612640a7819900e21fa49cb8fbb239a0e3409490070a520632039c6fd0dfe006a034c209040e2902028c4b90a29013618290e6807b0ab48524039842e280a01bc73325862c6200bc00f1525004e51f800f801e005c01b801301ba11cc508846900820d4404940378026286c02680392792004c01b40398026014200bc01300722662009c013010e022401e80dd00d24e4425384cf0072005c234853b008201cc23d944505161cec3a092730f561fd432f84e323920f942d5807727ca28d425e8417044610c432485f9066501de1a8858b1476088c3264073a722129ca22873b0e821eac3fa84e3239203e40b485b114f901a6234847300822a0420b827b235228c2009c087011200f406e80130072005c234847b032614ec020899f082e2654198932f0d02) (ReplayFast.packedGroup 6 0x65682a911f0e45064e7b48377031d062627a8339073d061e6c480bf1b2905e608a80b714fd053e0af923e81ab0ed47e940258432126406a814f0a4e4e34460857b004904f607c8d76827704f400f813a82bf102400940e785da039a0adc519004e04a20acd0c30c6a07da0abcd8901f2363a0a9cd97003e36220a8cd5b01f235720a5cd970216363a0a2c1451bb603e46ea41458216007c6e9412da1b2500c096818881d70a942fb80ea828735ec07f8d78828300c41a084f3208d03a601b8726807f03a401f40b19f3e02c209fca6513ce16d454e40238ab2008a001c4b5000504f673680f91ce504ee0858e6880d326ec03489f0826f0d7c2b540b186be02c2052c35f014904a61af832c824f0d7c1a6411f86be0d2a00fc371003d04661f7801e822f0f9c00f411588fe007a089c36f003d0446235801e82170dac00f410386d2007a07fc367003d03f61b2801e81f30d8c00f40f786c2007a078c373003d025617f809481df0dbc0c940ad88f202b2076c043030d03761bd815681ab141407e40cf889217b2064c2690025031625483aa818740dc8d08090817f0db400f40bb87c612141ef40b99fc2105c2cc40b788ea007a049c09300e5029e077809881470a2c15e409b94ca0a6451b4093818610ec2f58a04812303b41c9801e811f0fd400f408d8972004a045c349003d0226236846318690036083800c810f004c083805582b60152000c001020a040c06a40018002041c0b44083872201de0ac801e80b30164839406d8e66007a009c00d01aa01b400080131f8e028c398806f88c60102009c0bf001a0a04009406d801a004c145809a80b7434c9d2405381b60c4c8ac401f803e28d40838052807f4e5c9cf401f807e007c52c403f80a60a0451082990eaa295200fc01f00b60bb4029803f13b2292c26987151daa01d47d2403f9496016c4ec80f113e61a6c140828b1442282c1fb803e803f007c52b40678b9e199a02dc28b14160a6452a83a90502288409b803f852a26f200fc0531f460c24145801f04d22fac5ee8fa5001609a450b92e70e723b549a88be8803f09a40059139003e296401f8a1716ce2f7429e8be8807f0a2c51a403789161242005c7010c22019c045810500ee020c043806f006e1c043088067011612e4005863b0ae616343208f1f055a049a01bc0770106021c03785ff0e021844033808b04d201b420391350132102425c800b1eea1bc4377867b067a022478f8623055e01ac880803f09ca00dc40282a103560d4a01bc06b223e1734399805b006d022603b80830e021844033808b08121bc43778f7504d201b489a863f022a15849be806b1ac9021e380861100ce041c04540838cfa4bf431d86f080df1c043088067011601dc204913504d201b4037858d00d6021a037c06f00ee1c043088067011609a426c8409080e44d425c800b0dde3dd437886b10cf6045400d833d1e3e1914158822d0b52059424b80970106063c09f800724e23cfc049408382ca01b404c9103095e05e40418dad1b6a36c46d58d9f1b66147c0a5406f80ee1c043088067011609a425c806f09b2102489a808900d612bc2c686ef1eea1bc42e6937d0c7e3c7c15686930201022603b87010c22019c045826900da12e40378407226a026420480870dde03fc88f833d0e66020c6ab40878b1a19044d98d6080ef1c0430880670c3a022a033c0870972019c26c80770c7613a203bc07700cd021e006810b00ce045c2b9807680cf019c89a831725d1019e8ab800b00ce1f3c0438643080e042a033c06701123c7a033c08f011a01c433d8067055e0ab416d801b035a0a5c13681530459023e047808989720222047d15722da042c0058f1f055a0abc8b684f5011e190c033915725fa0894204833d0122088405b86b506b60104036817908c62932049c06d0132358c39980831b56367c3f18dae81230ac42d48493045a0ac415682af0dde02440f3851a812307f479b8100811f02340339157001615fc32085730b1a006c047822d0216175c25c85a9092613a2047c57f0ae6023400d8067001645b48148223061a123437280b7057616a2046c66f0a1e122c3844067a2ae4e14033810a810f15cc2bf800b10764a2433782b10191019e0058645097241dc78f86e5055e0ab4158826f023202da005c7010c22002c04580670ae618dc08b80868113455c00040678e021844005808b00ce01de2e285b9035a1bba033d1570016000200bc31b245d002e30e863122ae1c04308800b0116101c89a8409023e020c25c8f1f055a4bf403b867b067a47cc31a801720aa439482084d500b2040200bc06d02f1002e03b867b00ce18c48ab92fd23e618d431c86f9270a022425c8407226a102408f833d0106023400b89b30dde4df435a81ad02a216943998065001645842db408da0aa43948ac4017802e1b22044c63122ae18e4043d385021501de3188071a2ae40a483b810a80cf19ec366401f80ce1d54510801f04d209ec5ee40678eaa016e1408a2080af0d04292833e802f0d8c1b58e6c801b040c000c10b011e015c006807700023bc404d400180ae0004308800d002e022c16d813b0111015e16a8001011e015c03892b7256202ec11481a101261fec167873b1dc24bac00b85c70145015e000888b011a00340a24001801a01dc000805700ce044402d4067802e)) (q (ReplayFast.packedGroup 6 0x7fc0a6807505a647b42da873b0eda493c4eb82270261053e00e815f037a06a40068081001603640a792811461053e005800d029e074e1408a44829f057c00e81bd010206a400680d9042e4b3a06cc21d1339007600e858b02be06d40e181dd03a6157c2ee4081821a002c006808101f62912040c081001a09ac06c814f043b0a044cd414f842e49ca06cc1b5038601d40af81dd001a287c4ce8a3b05a64bac39c87411daa1e443fa821101b217942fa814f043a27c206cc4d3072e0bc40af81af093e00dc38c82c30d360e9c197831e8103086c03a800d01b20a04040421b836a070a0fad271037e07d210cc6ef0d66005a10bc65f1dbd084e03a80818102275a08bc117023f047c108c00d1471047e108820f07ca0c2403a829914e6002c53a846513ba0f1c08f85ab07d9083e10783e5036a076a108c10d1345083e086807300ea083c53a80c11345083e1f58072841b06d4080420b8226365a104ce29022638aa08fc11f138103de07b8e26840f02440d88152832f08c48e08196837b06f40d7419ba8660a6c14a8a4283230e9403a405786ae06f40cd80570012001c79f84c909e60cf421481908337066c7b542058aa214a47fe813d1e79080e6c780ff1b2908065a68dfc83fb03f48688dfa820b154408241ed861e48aa0ccd22b009a406a07bce2501ee38a209dd1c1046204ea0cbc1971af9062e10589b4826b062c02a40e9884a0ab409a40e5822e01fc006811100820394032804b01d1039601b8fbd03c601fc01681f9037a07a403581851c8a02dc0d7808d0906036c07281ed17ae0a045f0400383f60d5c1d48417037a06ec24e819906820c74003800283f73d7c19e840d067e13cc81c8082822f045c03a41f9837a06ec21941f7834e07d60da81ae827b06e4301813c83db092c70841e983da03c40f441ed83da03fc05f8e8e83db07b474941f383e603e400f8ea683e73a440858e9a83df1b8c6f4407d80fa485476641ed81f23a820f4c10b003e3a32015c12f0056063a052c0a520a6433a0f3c1f51365000e0dd8003001219d208cc11900e505260de8105013605220a3c52b024a1baa009c147002504ce099801280b7016c00941e59e42004a047c08f002503a6074801281d703ac00941e38e4e004a001c003002505360a6801283c33c8c00941df8da6004a033c067002500de01b8012807700ec009405780ae004a0c8c191002507768168012815b02b4009411b8236004a0edc889002501460288012809b013400941d98522004a0ebc1e5002505d60ba801283a313bc00941cf8656004a0e5c8530025072644b8012838f1d3c00941c58c36004a0e1d1f9002506fe7df8012837b135400941bb896a004a0dcc4d7002506d626c80128367101c00941b18806004a0d7c4e9002506ae2738012835312ec00941a7896e004a0cbc01f1aed06263508012827b0c140c140818102267208fc2951471041e027907280db0e3c03641058b3600ac2c940fd827a35e206bc15f0eed02c6058811e817b14cc0b640a19ed60d040c48fd28137166c0158f0680ff065c6ca404585a6458c3f887d30f161fac3c88ed50b5e1bd425880e1072e0fac2f384d3017a3be406b911d102644dc3cf862707ba01fc07e8443008a028439b812680eb004c0838a370352288c03a81a714d101d6009810700ea28dc04d828b0192283203ac013020e28dc17681a9144604144d08a67051612cc506809b052a1cc44df8041042a13444ed83b100ea01cc76a81b50b1a45349f6869b26d625e20d4c013020e09120d3c0130eaa0efa0d2c6190a8202943ce813683432d3480b411d8306166c01583051e0e047438d419d842200344eb41838e1e00ac2cd4147a26a002c76640d981b2266a099c281053228943aa8a72811f012c04741239ffe177a012c0250069037e257931d01be0ee208ec5512022164a086c105002503b6034821300e5023e25a80650866037a02dc5510b36165c8838125011d00ae02d802b01da05fc6ca40ed8056016c2c185890b0e05942978e450a5a14ac27985131d32397ca0f802902461d0c30680ed013a40440ea90ed1d4a411c0c340ed8c1a14ac75b85291d6614bc722810d09e6144c3c48eb50a92167c07685111bee19441308eb91d4a11342ce402b8a5214bc2c381a1028e04740d28b310d7605fc2c4858300e6060c27990470a5a14ac0d38617026600ac80841339e123b143708132823b004c0d0817f020e14ac2c48583081e0e840c184f3208e161c0a3852f0a5a144c0b281a723820754015819d03523a447558e43084e04720d4c0f921da3a7c72086d71bb1069e73880f91cf100ae0d0858900563e3400981070b0e051c81f858703de05a20d2c2ad2225060e294852b1d82161c2c185290342051c0bf81831cc63a1c0ea81d920223afa0c1c5890a5214b429781a102fe13cc82381651cc63a747548e49030643b208ec11d08dd06862c4852d02ae16248688d68833b395c07c8e58830700a42b14133948628041058072811f060c026901080b7160c03985890232023c52d85890232161c02d8a390232042614c8a7280b716242c381190a5214b41f2801314e641bc1cd83cb085a12240ce83a90a5604244d18ef12296283c535813300b506760098589023214a4295907714e9066e18e8fd3033313cc0c480111e7d065e6c780f71b11) (ReplayFast.packedGroup 6 0x10c71340039ad2004471580031c52003c0d883a1010e41840c2817f1c46386c70f80f91c4a1f340188db7207e059c6f64011800638a400781b1003e042c7128e2709d635a2007cdff0022386c01180031c5235a41be8e27070638940078e2b005a00a41948e1f02d6009a014cd69005a004470d8023000638a41be8e27070638940078e2b02ca009e37180290a8614647c28f470f7e09243bc807d00de04a2008c00f1c56008c0018e291ad20df47138543070638940088e310dc637fc86f825502ca05ec7c28e1f007e1efc3de80471b6e1de43f3815b08c6049a008cdff001e38ac36e8023000638a46b4837d1c4e150c1c18e25002205940bd818106ea387c7118027021e0282008c00f1c56000c7148d69005e0ca470f802307063894031801106fa389c2a190031b6e009c0b883748047003c715801f0216389471381411ad1003e0018e29001235a41c3840e8007003c7128003007a0122001c3e5001e38940198037007a38ac0338e27010611c40f1804f0c22005c00183d507ae38bc6f6930500ae0cdc0fa822103e2388c3268e1f0082008c04c4057817a05b40ec84f303d6015a04cc4411c65019e019800f1c4a0de46b4404f807a083a019c033007a003c7128049a0ce35a201ec03b007a03fc713403d807a00ec0078e2507ca001e39491a1000e0624a01403d807600ce0078e251c56040c6b4905f1c4d008e2ac85a100463cf4718801d0a2e00f2007c033001e0c8c1f280f700870d646b440338076083c6b4800f017e00cc024858f0f0a37fa019cded06fe389c1eb811e801f38ac01980ab1c4606446db800f0c22187c7168619038202647174033808600cc007404387ca082419181e10926077a019ce2b0c4a388c30c8e2f0c3e38b430883e50412070404c83a101120434a1c91d920e60f4470f8e271bda153c02183d70161003e1f282091ad2003c03a8073074638b400180af1bda0f6471786330065003e6b48e2b0a320f9410483a1014a386c6ff8089074238ac0338ded001e389c0278107201a38bc0b281a480cf1304039818100ce10aa055ce2b017e35a41f281ff0c4a02ac0198db6815f04349ea403386460e2402780730c9641cc0de8189035200cc6ff40ab8c4a03ba04cc123013102866db82731bd902761da86550a6e1274214827e811306c40444095834e06ba044c1a70379021e0d8806a81030594076407f81ca000a03ec0cb03c501c604d81052455000e00182990421000e539807101c6000c03e801d001201fc10d81fa80ff0024040407d803a002403f4003803a00240c4814d03f6045c03e80870006440c377408780121ca4868820080fb0074004807c80ff030c03ec1e902ba01fa038ca73021a007400481b503ba02dc56f405783ea13d480880170c1d00f62a1816f026e1ef430690ed1faa075413186f2807706d40ef401382220102005c40f001304340d9815f0012190431f800d007601ac285817d0442089c257803d00ae004c03881e500fa002c0a2407da08e40dc0fc9192802700f40af806b0026411c81b86c509fe13cc0fc91590d1e05cc05a4057836a00c47c68065068204040088537056a0ab415c82ff0142096c05a403d82be1bbc88180128077057c004864103660ea404381528013057c004803d0296057c0888041007a002402b8157036a06cc0af8f451ebe419429681c7225200ec79b85530dca132a02bc1b302be46c404e81110082045401e8009036a16342bb805701323b340a88f5f20ca071c894807d0075015e0af80570f9a055a03ec0db26f5015e0d9815f0c7607347a28156807b0024009c15f036601ac088804103f201f40bc858d03e5002e0d980130532084a004c1ab0366057c01e850b06b2411c81b81f90d8a20a4017864500120ab415b887d2366002c0bc400982be40dc0da81b30d8a002482384fd073e142c01783591052191402b849d088e07e479c8101095e03a48d9800b02be05e202bc1b30df20acc15f887d236500f60af8f39001a06cc01e8f45092a015c0c682b9057e0f142b681e7191900f60d5800d036a06cc0af8095236218ec06e80890e9a434486191a10aaa004400387e90202456401e82b7057202ac225839f0a0a1b1c2c689b31acd02ae05c81b708aa02bc2d4841d03fa05dc4d9409582be054a044c15f1e7219040ac408780ae052a03ec1f90819000e0488003010501560a48206805743440ab40178372057c0d78017039600ac04e80ab0bf618bc06b402b8392057c0e28017236606e40e5801d035e00dc00691f5013a49043178fc501ae14d47be80970269005e00b81b90b0203ac2c7801d010d006653f82991475005e00680171efa007402a815f001a06e40d783070c8647d400b86531efa00dc04b90e90bee148c0d481c9038a072c00e849b013200642f185390056474403e816103dd01f604c807d027e36ca00cc1b9035e06a405a812f034600aa00bc15f0c9a00340dc81af21d206a40e486430bf6072c00e80170082491c9178121037e3da404192391ea248b404a8019018e0974044846305320a2c5fc401d82be162c00e81b9039211e40eb81dd002e3b7a06bd2470fbe48ba00ecedf02be00740da81dd038600dc8d4858b043102060da81dc803b057c040801d037a06a4006814f0b56035c06c81ff029a01d40988a1f01ce28ca098c00b03a6))) (q (q (ReplayFast.packedGroup 6 0x76c80989eb00160d3c028401180120a640158a72801f0a34086821d000e01cc97387391daa4d440aa4009800e01cc0008075001e16bc1e38008801f008c0038299153a0a04518800f1502000403a80730516021450d82e113d1003e003829900e6000403a800925ce1d043fa8859153a1cec3b682c7010a0a0414a89e91462273490f8035154200e49834009821a001c039800100ea26bc42c87f50e5e0a644d68281052a0ef44cd8993132e487c01289b10c7a2652002c5ab009d000e1458a10800306d40ef800500120004184800f000611e4056801703e600a40a38602800700041848009000a000c0078013000e005c00891a1013604147b080288027001c20b81f900a9003e0da8095036a000c19c80090df6035400c801b0026003a00dc00700020014184800900d247041188d608033000c19d80268023001c0da806d032e0c140ca40038022000a00bc1b5000e40dc0f983070306487c0a3860301bd0046002800900020c2400b90f50032004400d801d00420134014c007238208c407e4021800e06d437d81a70a5a01a413f91c10462435c0a1401d800e066200dc1b5000e00041848009000a005c87a801900221bec0d3808300da0ed424e80b303321082008c1b50df6069c0678011000e026c092855300c2487c30191c1046204b407e4019800e005c87a800900320ecc0f9809b243e1a4a00bc007001211e409c801700960194018801b00e2001c000800500120c24026813a80370004004847906121b040b44017800e06d4004847902721bec0d3801701361124008c0110105005e003800908f2005c082814a802f06d438d8008800b002401d8005002704e40014005800e005c01d80090df6069c00981cf08f2001400e81470c0600842a8901b00360e640ab81b504fe127200ec1b5034e07cc04e86f0800b004c00b803b003a07cc00286f0803b002401d8147003a008402d87bb271a009e7c68002804320bc0f6401d828e170c03381ec802706d4003803b001204740094017802e00668748008802f001c01d8009002e004c04d921f0076007200bc35d0005004e01d800f8052052a004c00f001200ba007c009001e2a84009810d010226c2009c00f002e014c0094017875200640074009821a001c000830900760ea400b82ed00e6003c0048a7513460ec44ee828b141e0a0451282151dca01ac02380930c16009c6c04009800e00041d4807326a214f400487fb1002027c397802105922134003800100e60ef41408299240226544d68993133600944cb4021800e01cc29e89e9135e0b1c4268ed1139a00e424c80fa802f06d408d8007002e01cc000853d0df2003c01092fd0cfa4ddc2df86eb035a0062010d00903390026003811905da00b400480210081005e00080170057032413a401782120002007c02b00020a2c14c8281001e29cc5128731141d003e0038001050201cc019802b0a7a003c804800301b62752007c007006601cc00093510ff61cec140810d0056005c0074033950600bc5508001005604344d8803322962a7a019c0f3054500be000802f019202a2017c05d000100b604593510bce1ff439580ba805700ec0094023821a26ba000c1b50002077c00940018002005e06d8002800300340004011a1ae01b2000c001148e4f8452181d100550006000800d143e004412f80c9002d0046003800d143e28e426980730bce004400ec3a9003306d40d381af0006023c6b280d50045005e0038a3909a60bc403985e70e2e1fec39d8a45147647f400ac10d133900460da82f10236291438b87fb0e7604344ce808123fa28ea007c99b144e47f45184009800e0464309400780fa003c0038043007e015c001802d001203d406d80d121f601640cf80150721003e086800d002206d400381cb00de003a008c1b50006003407a8007039600740168009011206f48ac80d3091a004401780a7002e474400a818100f60c8405a4017836a00240038037003a000c07a81bd011200cc008801922b2005c01e86c708a2025c0e5803f005a0234048403d800e00fc00484f3069e463423881be8023002400381bd007e005c0318011069e021a019c1b50012076a00cc043005e001c01f8017237e4ed40194011800e00fc004838908e20122003c00d036a00240ee8007001f007400c4007800e004400481f700fd001e007803d208e001a008c1b5001e108c0e18f5e801f0434211801d0022068400790d9000a00c47c6903f001a083417f93f30169003e08684230022068400780091c250046211801121b201dc0168f39031d0046004801080ef002403b401f8f1a007a046c3790325021e00484a0810306c4193407d803a0002034d1f50279019e317820480b700b402d406383b200b2030c02d0199017e046862080af0024325404f811a229a013c02d004d01260dd87de808f00b4119403d8aee00b2017c227005900760da81c3036a002400e81dd007a000c01786ef204e07ca021c2210059007e07084b1072e007c21f87a0807f163c016403d8b1a00b2019c0090c8500be7af83150de100b6006802d003a066a016c06b000f0024003402b88f2004a014c1f30766000a013c0730102062c034402382a600ac001401580c2017c00a401f872e0eba008cd9504163622007ce0b02263852003c203030e001c6cb80f11b29000e0088e2b0006) (ReplayFast.packedGroup 3 0x144eb4009800e00340058003000201d40398009148a28e402280148013001c0068003000201d403991870552267400489d6801700340018a47000e000403a800300162914039810d01822672005d0b70006267402f89d7000e000c000807500e600261418a388007003c0048003230e0a2c00840038012003c064800b000500460038009001e0aa4064800100ea01cc4cc89d30506283a007c0090532002c53f85c70145002e004800b216e0c1c0ba81330532003c2318266801f001c000807500e626b4141819c801701bc00381b50002083c004829900ea01cc007915901b6043404f8011072e04ac4d88a9f0506)) (q (ReplayFast.packedGroup 2 0x1274504807922b2058a002c00d00060054003800b00821344001800d000a290c34e86f7000201d40398a390bce3be400f87fe8013000c006800508ee290a002c00d0006005400381b5000201d40068003001228ec254800b0dee01cc07080c1148a076c06483e51412482439c873d14721e2c2698283018a) (ReplayFast.packedGroup 1 0x381b5000201d40068003021a26740048a3b000a105c0dd800b00e628e40228283148a275c37c85c7009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26760 : (runProg 6 (evenMask 217) (s26760,get4 s26760 0) p26760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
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
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h64 h72 h76 h79 h80 h103 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u15 := (R u79 Z724 79)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1202,(R (R Z4823 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2056 u8 8),Z5648,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2828,(R Z7210 u10 10),Z2828,Z2828⟩⟩,⟨⟨Z267,Z4262,Z267,Z267⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z4887 u8 8) u72 72),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2297 45),Z5938,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2986,Z7664,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4538,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1592 93),Z5336,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3158⟩,⟨⟨Z1027,Z4718,Z1027,Z1027⟩,⟨Z1856,Z5461,Z1856,Z1856⟩,⟨Z2666,(R Z6825 u4 4),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4003 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1234,(R (R Z4839 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨Z2853,(R Z7341 u11 11),Z2853,Z2853⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4338 u103 103),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1471 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6032,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,Z7770,Z3018,Z3018⟩⟩,⟨⟨Z906,Z4579,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5373,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6564,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u93 Z1083 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5506,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6885 u11 11),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4024 u8 8) u72 72),Z88,Z88⟩,⟨(R u93 Z1292 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2197 44),Z5750,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2885,(R (R Z7530 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z504,Z4418,Z504,Z504⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5125,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3044,(R (R Z7847 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z936,(R Z4624 u103 103),Z936,Z936⟩,⟨Z1761,Z5399,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩,⟨⟨Z1137,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1137,Z1137⟩,⟨Z1967,Z5555,Z1967,Z1967⟩,⟨Z2769,(R (R Z6958 u64 64) u128 128),Z2769,Z2769⟩,Z3795⟩⟩,⟨⟨⟨Z183,(R (R Z4046 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1359 u92 92),(R (R Z4871 u8 8) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2245 44),Z5804,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2958,(R (R Z7622 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4470,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5168 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6260 u11 11),Z2435,Z2435⟩,(R u44 (R u28 Z3068 28) 44)⟩,⟨⟨Z986,Z4664,Z986,Z986⟩,⟨Z1819,(R Z5423 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z6752 u4 4) u10 10),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3551⟩,⟨⟨Z1175,(R (R Z4807 u8 8) u72 72),Z1175,Z1175⟩,⟨Z2001,Z5601,Z2001,Z2001⟩,⟨Z2785,Z7010,Z2785,Z2785⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1208,(R (R Z4827 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2073,Z5661,Z2073,Z2073⟩,⟨(R Z2836 u103 103),(R Z7254 u10 10),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z283,Z4278,Z283,Z283⟩,⟨(R u28 Z1424 28),(R (R Z4891 u8 8) u72 72),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2313 109),(R (R Z5968 u4 4) u11 11),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R (R Z7684 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z819 80),Z4546,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6460,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z1036 u92 92),Z4726,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1865 u108 108),(R Z5465 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2670,(R (R (R Z6847 u4 4) u64 64) u128 128),Z2670,Z2670⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4008 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1242,(R (R Z4843 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2170,(R Z5725 u103 103),Z2170,Z2170⟩,⟨(R Z2864 u64 64),(R (R (R Z7376 u11 11) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4358,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z5092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6068,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,(R (R Z7790 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z921,Z4588,Z921,Z921⟩,⟨Z1734,Z5379,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6584,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩,⟨⟨Z1107,(R (R Z4763 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨Z2731,Z6896,Z2731,Z2731⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4030 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z4859 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2231,(R Z5764 u103 103),Z2231,Z2231⟩,⟨(R Z2890 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4436,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1504 29),Z5139,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R Z6168 u64 64) u128 128),Z2382,Z2382⟩,Z3048⟩,⟨⟨Z958,(R Z4636 u103 103),Z958,Z958⟩,⟨Z1770,Z5404,Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩,⟨⟨Z1142,(R (R Z4795 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1972,(R Z5563 u103 103),Z1972,Z1972⟩,⟨Z2773,Z6967,Z2773,Z2773⟩,Z3816⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4140,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1406,(R (R Z4875 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5820 u103 103),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2969,Z7643,Z2969,Z2969⟩⟩,⟨⟨(R u80 Z708 80),Z4504,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5175,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6280 u11 11),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u28 Z991 28),Z4672,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1824,(R Z5435 u103 103),Z1824,Z1824⟩,⟨Z2649,(R (R (R (R Z6778 u4 4) u11 11) u64 64) u128 128),Z2649,Z2649⟩,Z3613⟩,⟨⟨Z1181,(R (R Z4811 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2032,(R Z5609 u103 103),Z2032,Z2032⟩,⟨Z2796,(R (R Z7026 u64 64) u128 128),Z2796,Z2796⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3991 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1216,(R (R Z4831 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2080 u72 72) u103 103),Z5671,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2840,(R Z7269 u10 10),Z2840,Z2840⟩⟩,⟨⟨Z293,Z4304,Z293,Z293⟩,⟨(R u28 Z1428 28),(R (R Z4895 u8 8) u72 72),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2318 109),(R Z5996 u4 4),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,(R (R Z7740 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5353,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z6480,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3209⟩,⟨⟨(R Z1040 u92 92),Z4732,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1869 u108 108),Z5479,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2674,(R Z6857 u4 4),Z2674,Z2674⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4014 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1251 u72 72),(R (R Z4847 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2183 u108 108),(R Z5731 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2869,(R (R (R Z7396 u11 11) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5101,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6092,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3033,Z7808,Z3033,Z3033⟩⟩,⟨⟨Z926,Z4607,Z926,Z926⟩,⟨Z1749,Z5385,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6608,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3373⟩,⟨⟨Z1117,(R (R Z4767 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1948,(R Z5534 u103 103),Z1948,Z1948⟩,⟨Z2749,(R Z6911 u10 10),Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4035 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,(R (R Z4863 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z5775,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2895 49),Z7572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4455,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R Z6200 u10 10),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3052⟩,⟨⟨Z970,(R Z4644 u103 103),Z970,Z970⟩,⟨Z1800,Z5409,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩,⟨⟨Z1146,(R (R Z4799 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1976,Z5584,Z1976,Z1976⟩,⟨Z2777,(R (R Z6981 u64 64) u128 128),Z2777,Z2777⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2254 44),(R Z5835 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2975,(R (R Z7651 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z714,Z4515,Z714,Z714⟩,⟨(R u29 Z1566 29),Z5314,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u28 Z998 28),Z4686,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u44 Z1832 44),Z5451,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2654,(R Z6806 u4 4),Z2654,Z2654⟩,Z3618⟩,⟨⟨Z1193,(R (R Z4815 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2038,Z5616,Z2038,Z2038⟩,⟨Z2804,(R (R Z7117 u64 64) u128 128),Z2804,Z2804⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3998 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1228,(R (R Z4835 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u109 Z2115 109),Z5713,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R (R (R Z7291 u10 10) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z297 u72 72),Z4326,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R Z4899 u8 8) u72 72),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u109 Z2323 109),(R Z6016 u4 4),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R (R Z7747 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z883,Z4563,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5363,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6536,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3237⟩,⟨⟨(R u93 Z1070 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5486 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2678,(R (R (R Z6877 u4 4) u64 64) u128 128),Z2678,Z2678⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,⟨Z2876,(R (R Z7500 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z492,(R Z4392 u103 103),Z492,Z492⟩,⟨(R u93 Z1492 93),Z5106,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,(R (R Z7817 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z931,Z4614,Z931,Z931⟩,⟨Z1755,(R Z5393 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6624,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩,⟨⟨Z1122,(R (R Z4787 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1956,Z5547,Z1956,Z1956⟩,⟨Z2762,Z6946,Z2762,Z2762⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4040 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u92 92),(R (R Z4867 u8 8) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2240 u108 108),(R Z5794 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4462,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1529 93),Z5158,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R u28 Z3061 28)⟩,⟨⟨Z980,Z4659,Z980,Z980⟩,⟨(R Z1814 u103 103),Z5416,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6719 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3531⟩,⟨⟨Z1155,(R (R Z4803 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1987,Z5595,Z1987,Z1987⟩,⟨Z2781,(R (R Z7000 u64 64) u128 128),Z2781,Z2781⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1415 28),(R (R Z4883 u8 8) u72 72),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u44 Z2259 44),Z5857,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2982,(R (R Z7659 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4526,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5321,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u28 Z1007 28),Z4700,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1848,Z5455,Z1848,Z1848⟩,⟨Z2662,(R Z6820 u4 4),Z2662,Z2662⟩,Z3633⟩,⟨⟨Z1198,(R (R Z4819 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2047,Z5635,Z2047,Z2047⟩,⟨Z2817,(R (R Z7169 u64 64) u128 128),Z2817,Z2817⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3978 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1203,(R (R Z4824 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2067,Z5653,Z2067,Z2067⟩,⟨Z2831,(R Z7212 u10 10),Z2831,Z2831⟩⟩,⟨⟨(R Z270 u8 8),Z4266,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1420 28),(R (R Z4888 u8 8) u72 72),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2299 45),(R Z5956 u4 4),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,(R (R Z7666 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4542,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5341,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2514 113),Z6444,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1028,Z4722,Z1028,Z1028⟩,⟨Z1857,Z5462,Z1857,Z1857⟩,⟨Z2667,(R Z6826 u4 4),Z2667,Z2667⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,(R (R Z4840 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2136,Z5722,Z2136,Z2136⟩,⟨Z2856,(R (R (R Z7342 u11 11) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z323 u8 8),Z4350,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1473 29),Z5078,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6036 u10 10),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,Z7771,Z3023,Z3023⟩⟩,⟨⟨Z907,Z4580,Z907,Z907⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3263⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z5507,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6887,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4025 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,Z5752,Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z505,Z4422,Z505,Z505⟩,⟨(R u29 Z1501 29),Z5127,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6156,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3045,(R (R Z7848 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z941,(R Z4627 u103 103),Z941,Z941⟩,⟨Z1762,Z5400,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩,⟨⟨Z1138,(R (R Z4792 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1968,Z5556,Z1968,Z1968⟩,⟨Z2770,Z6962,Z2770,Z2770⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4047 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1360,(R (R Z4872 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5811,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2959,(R (R Z7626 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5169 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6264 u11 11),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u44 (R u28 Z3072 28) 44)⟩,⟨⟨Z988,Z4666,Z988,Z988⟩,⟨(R u44 Z1820 44),Z5430,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2617 113),(R (R Z6760 u4 4) u10 10),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩,⟨⟨Z1177,(R (R Z4808 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2002,Z5603,Z2002,Z2002⟩,⟨Z2786,Z7011,Z2786,Z2786⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3987 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R (R Z4828 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2077 u103 103),(R Z5664 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2837 u103 103),(R (R (R Z7256 u10 10) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z290,Z4288,Z290,Z290⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z4892 u8 8) u72 72),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2314 109),(R Z5980 u4 4),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R (R Z7686 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4547,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5347,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6464,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z1037 u92 92),Z4727,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1866 u108 108),Z5471,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2671,(R Z6848 u4 4),Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4010 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1245,(R (R Z4844 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2171,(R Z5728 u103 103),Z2171,Z2171⟩,⟨(R Z2865 u64 64),(R (R (R Z7387 u11 11) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z5093,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6080,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,(R (R Z7795 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z922,(R Z4591 u103 103),Z922,Z922⟩,⟨Z1735,Z5380,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3335⟩,⟨⟨Z1108,(R (R Z4764 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1945,Z5530,Z1945,Z1945⟩,⟨Z2734,(R Z6904 u10 10),Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4031 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1322 28),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2232,(R Z5765 u103 103),Z2232,Z2232⟩,⟨(R Z2891 u128 128),(R (R Z7563 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4439 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5140 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z6172 u10 10) u11 11),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3049⟩,⟨⟨Z959,(R Z4639 u103 103),Z959,Z959⟩,⟨Z1788,Z5405,Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3495⟩,⟨⟨Z1143,(R (R Z4796 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1973,(R Z5564 u103 103),Z1973,Z1973⟩,⟨Z2774,(R (R Z6970 u64 64) u128 128),Z2774,Z2774⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4144,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1407 u92 92),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5824 u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2970,Z7644,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z710 80),Z4506,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5176,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z6284 u11 11),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z993,Z4679,Z993,Z993⟩,⟨(R u44 Z1826 44),Z5436,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,(R Z6793 u4 4),Z2651,Z2651⟩,Z3614⟩,⟨⟨Z1184,(R (R Z4812 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2033,Z5610,Z2033,Z2033⟩,⟨Z2797,(R (R Z7030 u64 64) u128 128),Z2797,Z2797⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3992 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1219,(R (R Z4832 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2081 u72 72) u103 103),Z5703,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2841,(R (R (R Z7271 u10 10) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z294 u72 72),Z4306,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R (R Z4896 u8 8) u72 72),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u109 Z2319 109),(R Z6000 u4 4),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z7742,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5356,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6484,Z2522,Z2522⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1041 u92 92),(R (R Z4752 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1870 u108 108),Z5480,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2675,(R Z6858 u4 4),Z2675,Z2675⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4015 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1252 u72 72),(R (R Z4848 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2184 u108 108),Z5732,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2870,(R (R (R Z7397 u11 11) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5102,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6096,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3034,(R (R Z7811 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z927,Z4608,Z927,Z927⟩,⟨Z1750,Z5386,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3375⟩,⟨⟨Z1118,(R (R Z4784 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1950,Z5540,Z1950,Z1950⟩,⟨Z2750,(R Z6912 u10 10),Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,(R (R Z4864 u8 8) u72 72),Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z5785,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2921 113),Z7573,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1510 29),Z5147,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),(R Z6204 u10 10),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u44 Z3055 44)⟩,⟨⟨Z971,(R Z4648 u103 103),Z971,Z971⟩,⟨Z1811,Z5412,Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3501⟩,⟨⟨Z1147,(R (R Z4800 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1978,Z5587,Z1978,Z1978⟩,⟨Z2778,Z6992,Z2778,Z2778⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4156,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5837 u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2976,Z7654,Z2976,Z2976⟩⟩,⟨⟨(R Z722 u77 77),Z4520,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1568 29),Z5316,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6404,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3105⟩,⟨⟨(R u28 Z1000 28),Z4687,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u44 Z1835 44),Z5452,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2659,(R Z6812 u4 4),Z2659,Z2659⟩,Z3619⟩,⟨⟨Z1195,(R (R Z4816 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2041,(R Z5617 u103 103),Z2041,Z2041⟩,⟨Z2805,(R (R Z7144 u64 64) u128 128),Z2805,Z2805⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3999 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1229,(R (R Z4836 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,(R (R (R Z7319 u11 11) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R Z4900 u8 8) u72 72),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u109 Z2325 109),(R Z6020 u4 4),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R (R Z7758 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z894,Z4564,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5369,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u93 Z1076 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z5487 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2679,(R (R (R Z6880 u4 4) u64 64) u128 128),Z2679,Z2679⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2188 u108 108),Z5739,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2878,Z7506,Z2878,Z2878⟩⟩,⟨⟨Z495,Z4406,Z495,Z495⟩,⟨(R u93 Z1493 93),(R Z5107 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6124,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3041,(R (R Z7841 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z932,Z4616,Z932,Z932⟩,⟨Z1756,(R Z5394 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩,⟨⟨Z1128,(R (R Z4788 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1957,Z5550,Z1957,Z1957⟩,⟨Z2763,Z6950,Z2763,Z2763⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4042 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u92 92),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2241,(R Z5795 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z7606,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4463,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),(R Z6244 u11 11),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u44 (R u28 Z3062 28) 44)⟩,⟨⟨Z983,Z4660,Z983,Z983⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6721 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3536⟩,⟨⟨Z1158,(R (R Z4804 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1996,Z5596,Z1996,Z1996⟩,⟨Z2782,Z7003,Z2782,Z2782⟩,Z3845⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4184,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z4884 u8 8) u72 72),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5860,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2983,Z7661,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4530,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1583 93),Z5330,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1018,Z4711,Z1018,Z1018⟩,⟨Z1850,(R Z5456 u103 103),Z1850,Z1850⟩,⟨Z2663,(R Z6821 u4 4),Z2663,Z2663⟩,Z3635⟩,⟨⟨Z1199,(R (R Z4820 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2052 u8 8),Z5636,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2818,(R (R Z7176 u10 10) u11 11),Z2818,Z2818⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3979 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1205,(R (R Z4825 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2068,Z5659,Z2068,Z2068⟩,⟨(R Z2834 u103 103),(R Z7248 u10 10),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z281,Z4270,Z281,Z281⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z4889 u8 8) u72 72),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2303 45),(R Z5960 u4 4),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2988,(R (R Z7677 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4543,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1594 93),Z5342,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1031,Z4723,Z1031,Z1031⟩,⟨Z1860,Z5463,Z1860,Z1860⟩,⟨Z2668,(R (R (R Z6828 u4 4) u64 64) u128 128),Z2668,Z2668⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4006 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1238,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1238,Z1238⟩,⟨(R u44 Z2138 44),Z5723,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2859,(R (R (R Z7361 u11 11) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z4354,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1474 29),Z5082,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,(R (R Z7775 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z908,Z4583,Z908,Z908⟩,⟨Z1723,Z5376,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6572,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3318⟩,⟨⟨Z1091,(R (R Z4761 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6888,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4027 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z5753 u103 103),Z2229,Z2229⟩,⟨(R Z2888 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4426,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1502 29),Z5136,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6160,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3046,(R (R Z7850 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z953,(R Z4628 u103 103),Z953,Z953⟩,⟨Z1763,Z5401,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩,⟨⟨Z1139,(R (R Z4793 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨Z2771,Z6963,Z2771,Z2771⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4048 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u28 Z1369 28),(R (R Z4873 u8 8) u72 72),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u44 Z2247 44),Z5814,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2962,(R (R Z7629 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4490,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5170 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2470 80),(R Z6272 u11 11),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3080⟩,⟨⟨Z989,Z4668,Z989,Z989⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨Z2626,(R (R (R (R Z6763 u4 4) u10 10) u64 64) u128 128),Z2626,Z2626⟩,Z3591⟩,⟨⟨Z1179,(R (R Z4809 u8 8) u72 72),Z1179,Z1179⟩,⟨Z2030,Z5605,Z2030,Z2030⟩,⟨Z2787,Z7012,Z2787,Z2787⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1212,(R (R Z4829 u8 8) u72 72),Z1212,Z1212⟩,⟨(R (R Z2078 u72 72) u103 103),Z5668,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),(R Z7259 u10 10),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z291,Z4296,Z291,Z291⟩,⟨(R u28 Z1426 28),(R (R Z4893 u8 8) u72 72),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2315 109),(R Z5984 u4 4),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z7733,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),Z5349,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1038,Z4728,Z1038,Z1038⟩,⟨Z1867,(R Z5473 u103 103),Z1867,Z1867⟩,⟨Z2672,(R Z6850 u4 4),Z2672,Z2672⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4011 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1248 u72 72),(R (R Z4845 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2179,(R Z5729 u103 103),Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R (R (R Z7391 u11 11) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5094 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6084,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3031,Z7803,Z3031,Z3031⟩⟩,⟨⟨Z923,(R Z4592 u103 103),Z923,Z923⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3337⟩,⟨⟨Z1111,(R (R Z4765 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1946,Z5531,Z1946,Z1946⟩,⟨Z2742,(R Z6907 u10 10),Z2742,Z2742⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4032 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R (R Z4861 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2234,(R Z5767 u103 103),Z2234,Z2234⟩,⟨(R Z2892 u128 128),(R (R Z7565 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z510,Z4442,Z510,Z510⟩,⟨(R u29 Z1507 29),Z5141,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),(R Z6184 u10 10),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3050⟩,⟨⟨Z960,(R Z4640 u103 103),Z960,Z960⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3496⟩,⟨⟨Z1144,(R (R Z4797 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1974,(R Z5565 u103 103),Z1974,Z1974⟩,⟨Z2775,Z6972,Z2775,Z2775⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4146,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1408 u92 92),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5825 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2972,Z7646,Z2972,Z2972⟩⟩,⟨⟨(R u80 Z711 80),Z4508,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5188,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R Z6288 u11 11),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u28 Z994 28),Z4681,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u44 Z1829 44),Z5438,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2652,(R Z6794 u4 4),Z2652,Z2652⟩,Z3615⟩,⟨⟨Z1186,(R (R Z4813 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2035,Z5611,Z2035,Z2035⟩,⟨Z2801,(R (R (R Z7067 u11 11) u64 64) u128 128),Z2801,Z2801⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3994 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1224 u8 8),(R (R Z4833 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2084 45),Z5708,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R (R (R Z7282 u10 10) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z295 u72 72),Z4314,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z4897 u8 8) u72 72),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2320 109),(R Z6008 u4 4),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,Z7743,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4559 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5359,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6488,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1042,(R (R Z4753 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1871,(R Z5484 u103 103),Z1871,Z1871⟩,⟨Z2676,(R (R (R Z6862 u4 4) u64 64) u128 128),Z2676,Z2676⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4016 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1253 u72 72),(R (R Z4849 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2185 u108 108),Z5735,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2872,Z7489,Z2872,Z2872⟩⟩,⟨⟨(R Z455 u77 77),Z4378,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),Z5103,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,(R (R Z7814 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z929,Z4611,Z929,Z929⟩,⟨Z1751,Z5387,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3378⟩,⟨⟨Z1119,(R (R Z4785 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1951,(R Z5543 u103 103),Z1951,Z1951⟩,⟨Z2754,(R Z6913 u10 10),Z2754,Z2754⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4038 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,(R (R Z4865 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R Z5792 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4459,Z554,Z554⟩,⟨(R u93 Z1527 93),Z5155,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6216 u10 10),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u28 Z3056 28)⟩,⟨⟨Z972,Z4651,Z972,Z972⟩,⟨(R Z1812 u103 103),Z5413,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3505⟩,⟨⟨Z1148,(R (R Z4801 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1983,Z5588,Z1983,Z1983⟩,⟨Z2779,Z6995,Z2779,Z2779⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5840,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2978,Z7655,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4521 u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1580 93),Z5317,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1002,Z4688,Z1002,Z1002⟩,⟨Z1845,Z5453,Z1845,Z1845⟩,⟨Z2660,(R (R (R Z6817 u4 4) u64 64) u128 128),Z2660,Z2660⟩,Z3620⟩,⟨⟨Z1196,(R (R Z4817 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2042,Z5618,Z2042,Z2042⟩,⟨Z2807,Z7147,Z2807,Z2807⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4000 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1231,(R (R Z4837 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,(R Z7320 u11 11),Z2850,Z2850⟩⟩,⟨⟨(R Z299 u72 72),Z4332,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1468 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6024 u4 4),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3005,(R (R Z7762 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z895,Z4575,Z895,Z895⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5370,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u93 Z1077 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5491,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2680,(R (R (R Z6882 u4 4) u64 64) u128 128),Z2680,Z2680⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4022 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z2879,(R (R Z7511 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z502,Z4410,Z502,Z502⟩,⟨(R u93 Z1495 93),Z5112,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6132,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,(R (R Z7842 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z933,Z4620,Z933,Z933⟩,⟨Z1759,Z5397,Z1759,Z1759⟩,⟨Z2574,(R (R Z6628 u64 64) u128 128),Z2574,Z2574⟩,Z3455⟩,⟨⟨Z1133,(R (R Z4789 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1962,(R Z5551 u103 103),Z1962,Z1962⟩,⟨Z2764,Z6954,Z2764,Z2764⟩,Z3793⟩⟩,⟨⟨⟨Z139,(R (R Z4043 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1357 u92 92),(R (R Z4869 u8 8) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2243 44),Z5799,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2942,Z7607,Z2942,Z2942⟩⟩,⟨⟨Z558,Z4466,Z558,Z558⟩,⟨(R u93 Z1531 93),Z5164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6248 u11 11),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u44 Z3066 44)⟩,⟨⟨Z984,Z4662,Z984,Z984⟩,⟨(R Z1817 u103 103),Z5419,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6722 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3540⟩,⟨⟨Z1167,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1167,Z1167⟩,⟨Z1998,Z5598,Z1998,Z1998⟩,⟨Z2783,Z7004,Z2783,Z2783⟩,Z3847⟩⟩,⟨⟨⟨Z247,Z4188,Z247,Z247⟩,⟨(R u28 Z1417 28),(R (R Z4885 u8 8) u72 72),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5863,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2984,Z7662,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4532,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1590 93),Z5331,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6432,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1021,Z4714,Z1021,Z1021⟩,⟨Z1851,Z5457,Z1851,Z1851⟩,⟨Z2664,(R Z6823 u4 4),Z2664,Z2664⟩,Z3637⟩,⟨⟨Z1200,(R (R Z4821 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z2053 u8 8),Z5641,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2820,(R (R Z7180 u10 10) u11 11),Z2820,Z2820⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1206,(R (R Z4826 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2070,Z5660,Z2070,Z2070⟩,⟨Z2835,(R Z7251 u10 10),Z2835,Z2835⟩⟩,⟨⟨Z282,Z4276,Z282,Z282⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z4890 u8 8) u72 72),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u45 Z2312 45),(R (R Z5964 u4 4) u10 10),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R (R Z7681 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4544,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5343,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2516 113),Z6456,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3183⟩,⟨⟨Z1034,Z4724,Z1034,Z1034⟩,⟨Z1863,Z5464,Z1863,Z1863⟩,⟨Z2669,(R Z6840 u4 4),Z2669,Z2669⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4007 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1240,(R (R Z4842 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2150 44),Z5724,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2861 u64 64),(R (R (R Z7369 u11 11) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z4356,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1475 29),Z5091,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),Z6056,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3028,(R (R Z7786 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨Z1733,Z5378,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3326⟩,⟨⟨Z1095,(R (R Z4762 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1940,Z5519,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6892,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4028 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R Z4858 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2230,Z5757,Z2230,Z2230⟩,⟨Z2889,(R (R Z7556 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z507 u76 76),Z4431,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1503 29),Z5138,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z6164,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3047,(R (R Z7852 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z957,(R Z4635 u103 103),Z957,Z957⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3491⟩,⟨⟨Z1140,(R (R Z4794 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1971,(R Z5562 u103 103),Z1971,Z1971⟩,⟨Z2772,Z6966,Z2772,Z2772⟩,Z3814⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4130,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1402,(R (R Z4874 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u44 Z2248 44),Z5816,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2965,(R (R Z7631 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z696 u10 10),Z4502,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u93 Z1536 93),(R Z5171 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2476 80),(R Z6276 u11 11),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z990,Z4671,Z990,Z990⟩,⟨(R u44 Z1823 44),Z5433,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R (R Z6767 u4 4) u11 11),Z2628,Z2628⟩,Z3595⟩,⟨⟨Z1180,(R (R Z4810 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2031,Z5608,Z2031,Z2031⟩,⟨Z2795,(R (R Z7015 u64 64) u128 128),Z2795,Z2795⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1214,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1214,Z1214⟩,⟨(R (R Z2079 u72 72) u103 103),Z5670,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),(R (R (R Z7264 u10 10) u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,Z4302,Z292,Z292⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z4894 u8 8) u72 72),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2316 109),(R Z5992 u4 4),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z7735,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1646 80),Z5352,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2520 113),Z6476,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z1039 u92 92),Z4730,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1868 u108 108),Z5478,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2673,(R (R (R Z6855 u4 4) u64 64) u128 128),Z2673,Z2673⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4012 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1250 u72 72),(R (R Z4846 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2180,(R Z5730 u103 103),Z2180,Z2180⟩,⟨Z2867,(R (R (R Z7394 u11 11) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6088,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,(R (R Z7807 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z924,Z4596,Z924,Z924⟩,⟨Z1737,(R Z5382 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3339⟩,⟨⟨Z1114,(R (R Z4766 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1947,Z5533,Z1947,Z1947⟩,⟨Z2748,(R Z6908 u10 10),Z2748,Z2748⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4034 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1342,(R (R Z4862 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,⟨Z2893,Z7568,Z2893,Z2893⟩⟩,⟨⟨(R Z511 u76 76),Z4444,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),Z5145,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z6188 u10 10),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3051⟩,⟨⟨Z967,(R Z4642 u103 103),Z967,Z967⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3498⟩,⟨⟨Z1145,(R (R Z4798 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1975,Z5583,Z1975,Z1975⟩,⟨Z2776,Z6979,Z2776,Z2776⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4148,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1409 u92 92),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2253 44),(R Z5832 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2973,Z7647,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z712 80),Z4510,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z5190,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z6292 u11 11) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z996,Z4683,Z996,Z996⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨Z2653,(R (R (R Z6805 u4 4) u64 64) u128 128),Z2653,Z2653⟩,Z3617⟩,⟨⟨Z1190,(R (R Z4814 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2036,Z5615,Z2036,Z2036⟩,⟨Z2802,(R (R Z7106 u64 64) u128 128),Z2802,Z2802⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3996 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1226 u8 8),(R (R Z4834 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2110 109),(R Z5709 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2844,(R (R (R Z7286 u10 10) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z296 u72 72),Z4318,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u28 Z1431 28),(R (R Z4898 u8 8) u72 72),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2322 109),(R Z6012 u4 4),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,Z7744,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5360,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4754 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z5485 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2677,(R (R (R Z6873 u4 4) u64 64) u128 128),Z2677,Z2677⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R (R Z4850 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z5736,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2873,Z7495,Z2873,Z2873⟩⟩,⟨⟨Z491,(R Z4390 u103 103),Z491,Z491⟩,⟨(R u93 Z1490 93),Z5104,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R Z6108 u11 11),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3037,(R (R Z7816 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z930,Z4612,Z930,Z930⟩,⟨Z1752,(R Z5390 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3385⟩,⟨⟨Z1121,(R (R Z4786 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1953,Z5544,Z1953,Z1953⟩,⟨Z2757,(R (R (R Z6931 u11 11) u64 64) u128 128),Z2757,Z2757⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4039 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1354 u92 92),(R (R Z4866 u8 8) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2239 u108 108),(R Z5793 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1528 93),(R Z5157 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R Z6228 u10 10),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u44 Z3060 44)⟩,⟨⟨Z979,Z4652,Z979,Z979⟩,⟨(R Z1813 u103 103),Z5414,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6714 u4 4) u10 10),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3506⟩,⟨⟨Z1154,(R (R Z4802 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1984,Z5591,Z1984,Z1984⟩,⟨Z2780,Z6996,Z2780,Z2780⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4176,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1414 28),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5851,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2979,Z7657,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4524 u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1581 93),Z5320,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u28 Z1004 28),Z4692,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1847,Z5454,Z1847,Z1847⟩,⟨Z2661,(R Z6819 u4 4),Z2661,Z2661⟩,Z3632⟩,⟨⟨Z1197,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1197,Z1197⟩,⟨Z2044,Z5620,Z2044,Z2044⟩,⟨Z2815,(R (R Z7151 u64 64) u128 128),Z2815,Z2815⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1232,(R (R Z4838 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,(R (R (R Z7331 u11 11) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u29 Z1470 29),(R (R Z4902 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R (R Z6028 u4 4) u64 64) u128 128),Z2329,Z2329⟩,⟨Z3006,(R (R Z7767 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z905,Z4576,Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5371,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u93 Z1082 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5499,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6884 u10 10),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩,⟨⟨⟨Z87,(R (R Z4023 u8 8) u72 72),Z87,Z87⟩,⟨(R u93 Z1287 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2191 44),Z5749,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2882,Z7526,Z2882,Z2882⟩⟩,⟨⟨Z503,Z4412,Z503,Z503⟩,⟨(R u93 Z1497 93),Z5114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3043,(R (R Z7845 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z934,(R Z4623 u103 103),Z934,Z934⟩,⟨Z1760,Z5398,Z1760,Z1760⟩,⟨Z2575,Z6656,Z2575,Z2575⟩,Z3456⟩,⟨⟨Z1134,(R (R Z4790 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨Z2768,Z6955,Z2768,Z2768⟩,Z3794⟩⟩,⟨⟨⟨Z177,(R (R Z4044 u8 8) u72 72),Z177,Z177⟩,⟨Z1358,(R (R Z4870 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u44 Z2244 44),Z5800,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2946,(R (R Z7611 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),Z4468,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5165 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6256 u11 11),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R u28 Z3067 28)⟩,⟨⟨Z985,Z4663,Z985,Z985⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R (R Z6730 u4 4) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3547⟩,⟨⟨Z1170,(R (R Z4806 u8 8) u72 72),Z1170,Z1170⟩,⟨Z2000,Z5599,Z2000,Z2000⟩,⟨Z2784,(R (R Z7008 u64 64) u128 128),Z2784,Z2784⟩,Z3848⟩⟩,⟨⟨⟨Z256,Z4254,Z256,Z256⟩,⟨(R u28 Z1418 28),(R (R Z4886 u8 8) u72 72),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5869,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2985,Z7663,Z2985,Z2985⟩⟩,⟨⟨(R u79 Z768 79),Z4534,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5334,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2512 113),Z6436,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z1854,Z5459,Z1854,Z1854⟩,⟨Z2665,(R Z6824 u4 4),Z2665,Z2665⟩,Z3639⟩,⟨⟨Z1201,(R (R Z4822 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2055 u8 8),Z5644,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2822,(R (R (R (R Z7187 u10 10) u11 11) u64 64) u128 128),Z2822,Z2822⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26760 ok26760)
